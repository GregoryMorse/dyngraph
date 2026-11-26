module

public import LNF.Irreducible.LoopCost
public import LNF.Irreducible.RescanCost
public import LNF.Irreducible.ClaimAction

public section

/-! The closure's cost bound in the shape of `irred:prop:worst` (single-visit charging).

`propCost` is `propagate` charged `scan` examinations at every stage that writes; a call walks at
most `fuel` stages, so costs at most `fuel · scan` (`propCost_le`).  A claim issues one call per pair
of its groups (at most `L`), so each claim costs at most `L · fuel · scan`, and the loop of
`LoopCost` totals at most `|seeds| + |U| · (D + L · fuel · scan)`: with `L ≤ m + R_max`,
`fuel ≤ n`, `scan ≤ R_max`, the `(m + R_max) · n · R_max` term per vertex of the proposition. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem propCost_le (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (v w scan : Nat) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), propCost anc hdr v w scan n hh ms ≤ n * scan := by
  intro n
  induction n with
  | zero => intro hh ms; simp [propCost]
  | succ n ih =>
    intro hh ms
    cases hh with
    | none => simp [propCost]
    | some h =>
      unfold propCost
      by_cases a : anc h w = true
      · simp [a]
      · by_cases pr : ms.ent h v w
        · simp [a, pr]
        · have := ih (hdr h) (addRecs anc ms (markIrr ms h) h v w)
          have e : (n + 1) * scan = n * scan + scan := Nat.succ_mul n scan
          simp [a, pr]
          omega

/-- A pop's work: the propagation cost of each of its calls. -/
@[expose] noncomputable def popCost (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (head fuel scan : Nat)
    (L : List (Nat × Nat)) (ms : MState) : Nat :=
  (L.foldl (fun (acc : Nat × MState) c =>
    (acc.1 + propCost anc hdr c.1 c.2 scan (fuel + 1) (some head) acc.2,
     (propagate anc hdr c.1 c.2 (fuel + 1) (some head) acc.2).2)) (0, ms)).1

theorem popCost_le (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (head fuel scan : Nat) :
    ∀ (L : List (Nat × Nat)) (ms : MState) (a : Nat),
      (L.foldl (fun (acc : Nat × MState) c =>
        (acc.1 + propCost anc hdr c.1 c.2 scan (fuel + 1) (some head) acc.2,
         (propagate anc hdr c.1 c.2 (fuel + 1) (some head) acc.2).2)) (a, ms)).1 ≤
        a + L.length * ((fuel + 1) * scan) := by
  intro L
  induction L with
  | nil => intro ms a; simp
  | cons c L ih =>
    intro ms a
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (propagate anc hdr c.1 c.2 (fuel + 1) (some head) ms).2
      (a + propCost anc hdr c.1 c.2 scan (fuel + 1) (some head) ms)
    have h2 := propCost_le anc hdr c.1 c.2 scan (fuel + 1) (some head) ms
    rw [Nat.succ_mul]
    omega

theorem popCost_bound (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (head fuel scan : Nat)
    (L : List (Nat × Nat)) (ms : MState) :
    popCost anc hdr head fuel scan L ms ≤ L.length * ((fuel + 1) * scan) := by
  have := popCost_le anc hdr head fuel scan L ms 0
  unfold popCost
  omega

/-- **The closure's total examination cost.**  Any terminal run of the guarded loop whose claims are
inside `U`, each claim emitting at most `D` keys and issuing at most `L` calls on propagation walks
of at most `fuel + 1` stages over `scan`-record stores, costs at most
`|seeds| + |U| · (D + L · (fuel + 1) · scan)`. -/
theorem closure_cost_bound (emit : Nat → List Nat) (c : Nat → Nat) {seeds cl' U : List Nat} {k D L fuel scan : Nat}
    (r : RunC emit c (seeds, []) ([], cl') k) (inU : ∀ v ∈ cl', v ∈ U)
    (hD : ∀ v, (emit v).length ≤ D) (hC : ∀ v, c v ≤ L * ((fuel + 1) * scan)) :
    k ≤ seeds.length + U.length * (D + L * ((fuel + 1) * scan)) :=
  runC_bound r inU hD hC

/-- The number of calls of a pop is at most the predecessor count of `v` plus the record entries it
carries: the `L ≤ m + R_max` of the bound. -/
theorem callsOf_length_le (E : CollEnv) (head v : Nat) :
    (callsOf E head v).length ≤ (E.pred v).length + ((E.recs v).map fun p => p.2.length).sum := by
  classical
  unfold callsOf
  rw [List.length_map]
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  unfold loopPredsActual
  rw [List.length_flatMap]
  have key : ∀ (l : List (Nat × List Nat)),
      (l.map fun zZ => (zZ.2.filterMap fun xt =>
        if xt = zZ.1 ∨ E.isBack xt zZ.1 then none
        else
          let x' := if (some head : Option Nat) = none then xt else E.flhp xt (some head)
          if some x' ≠ some head then some (x', (xt, zZ.1)) else none).length).sum ≤
        (l.map fun p => p.2.length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have := List.length_filterMap_le (fun xt =>
        if xt = a.1 ∨ E.isBack xt a.1 then none
        else
          let x' := if (some head : Option Nat) = none then xt else E.flhp xt (some head)
          if some x' ≠ some head then some (x', (xt, a.1)) else none) a.2
      exact Nat.add_le_add this ih
  have := key ((v, E.pred v) :: E.recs v)
  simp only [List.map_cons, List.sum_cons] at this
  exact this

/-! ### Entry counts are the stored record count

`recsOf` lists the record entries of a vertex from its cells, and the total predecessor-set size is
the vertex's record count `recCount` (hence at most `R`): this instantiates `scan` and the record part
of `L`. -/

open Classical in
theorem countP_ite_one (L : List Nat) (g : Nat → Prop) :
    (L.map fun b => if g b then 1 else 0).sum = L.countP (fun b => decide (g b)) := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.countP_cons, ih]; omega

open Classical in
theorem sum_countP_swap (g : Nat → Nat → Prop) (L2 : List Nat) : ∀ (L1 : List Nat),
    (L1.map fun a => L2.countP (fun b => decide (g a b))).sum =
      (L2.map fun b => L1.countP (fun a => decide (g a b))).sum := by
  intro L1
  induction L1 with
  | nil =>
    have z : ∀ L : List Nat, (L.map fun _ : Nat => (0 : Nat)).sum = 0 := fun L => by
      induction L with
      | nil => rfl
      | cons x L ih => simp [ih]
    simp [List.countP_nil, z]
  | cons a L1 ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have e : (L2.map fun b => (a :: L1).countP (fun a' => decide (g a' b))) =
        L2.map (fun b => L1.countP (fun a' => decide (g a' b)) + if g a b then 1 else 0) := by
      apply List.map_congr_left; intro b _
      by_cases h : g a b <;> simp [List.countP_cons, h]
    rw [e]
    have : ∀ (L : List Nat) (f h' : Nat → Nat), ((L.map fun b => f b + h' b)).sum =
        (L.map f).sum + (L.map h').sum := by
      intro L f h'
      induction L with
      | nil => simp
      | cons x L ih => simp [ih]; omega
    rw [this, countP_ite_one L2 (g a)]
    omega

open Classical in
theorem filterMap_len_sum (g : Nat → Nat → Prop) (U : List Nat) : ∀ (L1 : List Nat),
    ((L1.filterMap fun z => if (U.filter fun f => decide (g z f)) = [] then none
      else some (z, U.filter fun f => decide (g z f))).map fun p => p.2.length).sum =
      (L1.map fun z => U.countP (fun f => decide (g z f))).sum := by
  intro L1
  induction L1 with
  | nil => simp
  | cons a L ih =>
    simp only [List.filterMap_cons]
    by_cases h : (U.filter fun f => decide (g a f)) = []
    · have : U.countP (fun f => decide (g a f)) = 0 := by
        rw [List.countP_eq_length_filter, h]; rfl
      rw [if_pos h]
      simp only [List.map_cons, List.sum_cons]
      rw [ih, this]; simp
    · rw [if_neg h]
      simp only [List.map_cons, List.sum_cons, ih]
      rw [List.countP_eq_length_filter]

open Classical in
theorem recsOf_sum (verts : List Nat) (g : Nat → Nat → Prop) :
    ((recsOfCells verts g).map fun p => p.2.length).sum =
      (verts.map fun z => verts.countP (fun f => decide (g z f))).sum :=
  filterMap_len_sum g verts verts

open Classical in
/-- **The record entries of `v` number `recCount`.**  When the state's cells are the collapse's
records of `v`, the entry sets `recsOf` lists total exactly `recCount` of the collapse. -/
theorem recs_entries_eq (verts : List Nat) (s : MState) (K : CState) (v : Nat)
    (h : ∀ z f, s.ent v z f ↔ (f, z) ∈ K.ent v) :
    ((recsOf verts s v).map fun p => p.2.length).sum = recCount K verts v := by
  unfold recsOf
  rw [recsOf_sum]
  have swap := sum_countP_swap (fun z f => s.ent v z f) verts verts
  rw [swap]
  unfold recCount pairs
  rw [List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro f _
  simp only [Function.comp_apply, List.countP_map]
  apply List.countP_congr
  intro z _
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact h z f

/-- The record count of one header is at most `R`. -/
theorem recCount_le_recSize (K : CState) (verts O : List Nat) {h : Nat} (hO : h ∈ O) :
    recCount K verts h ≤ recSize K verts O := by
  unfold recSize
  have : ∀ L : List Nat, h ∈ L → recCount K verts h ≤ (L.map (recCount K verts)).sum := by
    intro L
    induction L with
    | nil => intro m; cases m
    | cons a L ih =>
      intro m
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · have := ih m; omega
  exact this O hO

/-- A sum over a duplicate-free sublist is at most the sum over the whole list. -/
theorem sum_le_of_nodup_subset (f : Nat → Nat) (L : List Nat) : ∀ (U : List Nat), L.Nodup →
    (∀ v ∈ L, v ∈ U) → (L.map f).sum ≤ (U.map f).sum := by
  induction L with
  | nil => intro U _ _; simp
  | cons a L ih =>
    intro U nd sub
    have ha : a ∈ U := sub a List.mem_cons_self
    have nd' := List.nodup_cons.mp nd
    have sub' : ∀ v ∈ L, v ∈ U.erase a := fun v hv =>
      (List.mem_erase_of_ne (fun e => nd'.1 (by rw [← e]; exact hv))).mpr
        (sub v (List.mem_cons_of_mem _ hv))
    have h1 := ih (U.erase a) nd'.2 sub'
    have h2 : (U.map f).sum = f a + ((U.erase a).map f).sum := by
      clear h1 sub sub' nd nd' ih
      induction U with
      | nil => cases ha
      | cons b U ih2 =>
        by_cases e : b = a
        · subst e; simp
        · have ha' : a ∈ U := by
            rcases List.mem_cons.mp ha with h | h
            · exact absurd h.symm e
            · exact h
          rw [List.erase_cons_tail (by simpa using e)]
          simp only [List.map_cons, List.sum_cons]
          rw [ih2 ha']; omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Each vertex is charged once.**  A terminal run of the guarded loop, from the seeds, costs at most
`|seeds|` plus the sum over the vertex universe of (fan-out + claim cost). -/
theorem closure_cost_total (emit : Nat → List Nat) (c : Nat → Nat) {seeds cl' U : List Nat} {k : Nat}
    (r : RunC emit c (seeds, []) ([], cl') k) (inU : ∀ v ∈ cl', v ∈ U) :
    k ≤ seeds.length + (U.map fun v => (emit v).length + c v).sum := by
  obtain ⟨new, e1, e2⟩ := runC_cost r
  have nd : cl'.Nodup := runC_nodup r List.nodup_nil
  have e1' : cl' = new := by simpa using e1
  subst e1'
  have := sum_le_of_nodup_subset (fun v => (emit v).length + c v) cl' U nd inU
  simp only [e2]
  omega

theorem sum_map_le_of_mem (U : List Nat) (f g : Nat → Nat) (h : ∀ v ∈ U, f v ≤ g v) :
    (U.map f).sum ≤ (U.map g).sum := by
  induction U with
  | nil => simp
  | cons a U ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    omega

theorem sum_map_mul (U : List Nat) (f : Nat → Nat) (W : Nat) :
    (U.map fun v => f v * W).sum = (U.map f).sum * W := by
  induction U with
  | nil => simp
  | cons a U ih => simp [ih, Nat.add_mul]

theorem sum_map_add (U : List Nat) (f g : Nat → Nat) :
    (U.map fun v => f v + g v).sum = (U.map f).sum + (U.map g).sum := by
  induction U with
  | nil => simp
  | cons a U ih => simp [ih]; omega

/-- **The closure cost in the paper's shape.**  Let `Λ v` bound the fan-out and the calls of a pop of `v`
(its predecessor count plus its record entries) and `W = (fuel + 1) · scan` bound one call.  If the
`Λ` total over the universe is at most `M = m + R_max`, a terminal run costs at most
`|seeds| + M · (1 + W)`. -/
theorem closure_cost_paper (emit : Nat → List Nat) (c : Nat → Nat) {seeds cl' U : List Nat} {k : Nat}
    (Λ : Nat → Nat) (W M : Nat)
    (r : RunC emit c (seeds, []) ([], cl') k) (inU : ∀ v ∈ cl', v ∈ U)
    (hE : ∀ v ∈ U, (emit v).length ≤ Λ v) (hc : ∀ v ∈ U, c v ≤ Λ v * W)
    (hΛ : (U.map Λ).sum ≤ M) :
    k ≤ seeds.length + M * (1 + W) := by
  have t := closure_cost_total emit c r inU
  have s1 : (U.map fun v => (emit v).length + c v).sum ≤ (U.map fun v => Λ v + Λ v * W).sum :=
    sum_map_le_of_mem U _ _ (fun v hv => Nat.add_le_add (hE v hv) (hc v hv))
  have s2 : (U.map fun v => Λ v + Λ v * W).sum = (U.map Λ).sum + (U.map Λ).sum * W := by
    rw [sum_map_add, sum_map_mul]
  rw [s2] at s1
  have := Nat.mul_le_mul_right (1 + W) hΛ
  have e : (U.map Λ).sum + (U.map Λ).sum * W = (U.map Λ).sum * (1 + W) := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

open Classical in
/-- The predecessor lists, taken over the vertex list, total the edge count. -/
theorem sum_pred_edgeCount (C : NConf Nat) (verts : List Nat) :
    (verts.map fun v => (verts.filter fun u => decide (C.edge u v)).length).sum =
      edgeCount C verts := by
  have swap := sum_countP_swap (fun a b => C.edge b a) verts verts
  unfold edgeCount pairs
  rw [List.countP_flatMap]
  have e1 : (verts.map fun v => (verts.filter fun u => decide (C.edge u v)).length) =
      verts.map fun a => verts.countP (fun b => decide (C.edge b a)) := by
    apply List.map_congr_left; intro v _
    rw [List.countP_eq_length_filter]
  rw [e1, swap]
  congr 1
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, List.countP_map]
  rfl

open Classical in
/-- **The closure cost bound with `m` and `R` instantiated.**  Over the vertex order `O` (a permutation
of `verts`), let a pop of `v` carry `predN v` predecessors (the in-neighbours among `verts`) and
`recN v` record entries (its `recCount` in the collapse `K`).  If a pop's fan-out and its cost are
bounded by those counts (the latter times the per-call walk cost `W`), a terminal run costs at most
`|seeds| + (m + R) · (1 + W)`. -/
theorem closure_cost_mR (C : NConf Nat) (K : CState) (verts O : List Nat) (hperm : O.Perm verts)
    (emit : Nat → List Nat) (c : Nat → Nat) {seeds cl' : List Nat} {k : Nat}
    (predN recN : Nat → Nat) (W : Nat)
    (hpred : ∀ v ∈ verts, predN v = (verts.filter fun u => decide (C.edge u v)).length)
    (hrec : ∀ v ∈ O, recN v = recCount K verts v)
    (r : RunC emit c (seeds, []) ([], cl') k) (inU : ∀ v ∈ cl', v ∈ O)
    (hE : ∀ v ∈ O, (emit v).length ≤ predN v + recN v)
    (hc : ∀ v ∈ O, c v ≤ (predN v + recN v) * W) :
    k ≤ seeds.length + (edgeCount C verts + recSize K verts O) * (1 + W) := by
  have sp : (O.map predN).sum = edgeCount C verts := by
    rw [← sum_pred_edgeCount C verts]
    have e1 : (O.map predN).sum = (O.map fun v => (verts.filter fun u => decide (C.edge u v)).length).sum :=
      congrArg List.sum (List.map_congr_left (fun v hv => hpred v (hperm.subset hv)))
    rw [e1]
    exact (hperm.map _).sum_nat
  have sr : (O.map recN).sum = recSize K verts O := by
    unfold recSize
    exact congrArg List.sum (List.map_congr_left hrec)
  exact closure_cost_paper emit c (U := O) (fun v => predN v + recN v) W _ r inU hE hc
    (by rw [sum_map_add, sp, sr]; exact Nat.le_refl _)

end LNF.Irreducible
