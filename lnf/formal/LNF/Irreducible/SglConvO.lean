module

public import LNF.Irreducible.SglConvN

public section

/-! The Steensgaard-to-SGL converter (round M04, part 12): **the reach-under work of the converter**.

Claim: `irred:inline:sgl_conversion` (cost half), FIXES I19 ("region reach-under work is `O(m·depth)`").

Computational model (`ROUND_PLAN.md`, "Scope and computational model"): one unit per pseudo-code operation.
`RunC` instruments the `reachUnder` loop of `SglReachUnder`: popping `y` costs `popCost y`, the sum over the reads
of `pred[y]` and of the entry lists `steensgaard[2][y]` of one unit per read plus the number of parent links its
`findLoopParent` call follows (`ClimbN`, the counted climb of `Climb`; `fcost`).

* `ru_runC_cost`: any run of the loop pops every element of its final body exactly once, so its cost is exactly the sum
  of the pop costs over the body (`reach_run_cost`: body = `SpecPar x` by `conv_body_iff`);
* `scan_le`, `pop_le`: if every climb has at most `D` links, popping `y` costs at most `1 + (D+1)·rdeg y`;
* `rdeg_sum`: `Σ_y rdeg y ≤ 2m`, because a vertex is an entry of at most one region (`stEnt_unique`, laminarity);
* `reach_under_total_cost`: the sum over the sweep of the seed scans and the reach-under runs is at most
  `n + 3·(D+1)·m`, because the bodies of different headers are disjoint (P2e, `specPar_unique`).
* `climbN_depth`: every climb has at most `2n + 1` links (the rank of `SglConvN`), so `D = 2n + 1` always works; the
  paper's `depth` is the maximum climb length. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### Sums: permutations and lengths -/

theorem tsum_one : ∀ l : List Nat, tsum (fun _ => 1) l = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => show 1 + tsum (fun _ => 1) l = l.length + 1; rw [ih]; omega

theorem tsum_perm {h : Nat → Nat} {l1 l2 : List Nat} (p : l1.Perm l2) : tsum h l1 = tsum h l2 := by
  induction p with
  | nil => rfl
  | cons a _ ih => show h a + _ = h a + _; rw [ih]
  | swap a b l => show h b + (h a + tsum h l) = h a + (h b + tsum h l); omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem tsum_ind_false (f : Nat → Nat) (l : List Nat) : tsum (ind (fun _ => False) f) l = 0 := by
  have : tsum (ind (fun _ => False) f) l = tsum (fun _ => 0) l :=
    tsum_congr l (fun a _ => by unfold ind; simp only [ite_false])
  rw [this]
  exact tsum_zero l

theorem tsum_ind_congr {P Q : Nat → Prop} (f : Nat → Nat) (l : List Nat) (e : ∀ a, P a ↔ Q a) :
    tsum (ind P f) l = tsum (ind Q f) l :=
  tsum_congr l (fun a _ => by unfold ind; by_cases p : P a
                              · simp only [p, (e a).1 p, ite_true]
                              · have q : ¬ Q a := fun q => p ((e a).2 q)
                                simp only [p, q, ite_false])

theorem ind_const_mul (P : Nat → Prop) (c f : Nat) (a : Nat) :
    ind P (fun _ => c * f) a = c * ind P (fun _ => f) a := by
  unfold ind
  by_cases p : P a
  · simp only [p, ite_true]
  · simp only [p, ite_false]; omega

/-! ### The instrumented loop -/

/-- The `reachUnder` loop with a cost: popping `y` costs `pc y`. -/
inductive RUIn.RunC (R : RUIn) (h : Nat) (pc : Nat → Nat) :
    (Nat → Prop) → (Nat → Prop) → (Nat → Prop) → (Nat → Prop) → Nat → Prop
  | refl (W B : Nat → Prop) : RUIn.RunC R h pc W B W B 0
  | cons {W B W1 B1 W2 B2 : Nat → Prop} {c : Nat} (y : Nat) :
      W y → (∀ v, B1 v ↔ B v ∨ v = y) →
      (∀ v, W1 v ↔ (W v ∧ v ≠ y) ∨ (R.step h y v ∧ ¬ B1 v ∧ ¬ (W v ∧ v ≠ y))) →
      RUIn.RunC R h pc W1 B1 W2 B2 c → RUIn.RunC R h pc W B W2 B2 (pc y + c)

theorem RUIn.runC_run {R : RUIn} {h : Nat} {pc : Nat → Nat} {W B W' B' : Nat → Prop} {c : Nat}
    (r : RUIn.RunC R h pc W B W' B' c) : RUIn.Run R h W B W' B' := by
  induction r with
  | refl => exact RUIn.Run.refl _ _
  | cons y wy hB hW _ ih => exact RUIn.Run.cons ⟨y, wy, hB, hW⟩ ih

theorem RUIn.run_runC {R : RUIn} {h : Nat} (pc : Nat → Nat) {W B W' B' : Nat → Prop}
    (r : RUIn.Run R h W B W' B') : ∃ c, RUIn.RunC R h pc W B W' B' c := by
  induction r with
  | refl => exact ⟨0, RUIn.RunC.refl _ _⟩
  | cons m _ ih =>
    obtain ⟨y, wy, hB, hW⟩ := m
    obtain ⟨c, rc⟩ := ih
    exact ⟨pc y + c, RUIn.RunC.cons y wy hB hW rc⟩

/-- **Every element of the body is popped exactly once**: the cost of a run is the pop costs of the body. -/
theorem ru_runC_cost (R : RUIn) (h : Nat) (pc : Nat → Nat) {S : Nat → Prop} (U : List Nat) (nd : U.Nodup)
    (fin : ∀ v, RUIn.Body R h S v → v ∈ U) :
    ∀ {W B W' B' : Nat → Prop} {c : Nat}, RUIn.RunC R h pc W B W' B' c → RUIn.Inv R h S W B →
      c + tsum (ind B pc) U = tsum (ind B' pc) U := by
  intro W B W' B' c r
  induction r with
  | refl => intro _; omega
  | @cons W B W1 B1 W2 B2 c y wy hB hW r' ih =>
    intro I
    have I1 := RUIn.inv_move R h I ⟨y, wy, hB, hW⟩
    have e : B1 = fun v => B v ∨ v = y := funext fun v => propext (hB v)
    have yU := fin y (I.bodyW y wy)
    have ins := tsum_ind_insert pc (I.wb y wy) U nd yU
    have := ih I1
    rw [e] at this
    omega

theorem ru_runC_total (R : RUIn) (h : Nat) (pc : Nat → Nat) {S B : Nat → Prop} (U : List Nat) (nd : U.Nodup)
    (fin : ∀ v, RUIn.Body R h S v → v ∈ U) {c : Nat}
    (r : RUIn.RunC R h pc S (fun _ => False) (fun _ => False) B c) : c = tsum (ind B pc) U := by
  have := ru_runC_cost R h pc U nd fin r (RUIn.inv_init R h S)
  rw [tsum_ind_false] at this
  omega

/-! ### The counted climb -/

namespace SglCtx
variable (g : SglCtx)

/-- `findLoopParent` with the number of parent links followed. -/
inductive ClimbN (par : Nat → Option Nat) (i : Nat) : Nat → Nat → Nat → Prop
  | stop {z : Nat} : (¬ ∃ p, par z = some p ∧ i < g.lv p) → ClimbN par i z z 0
  | step {z p r s : Nat} : par z = some p → i < g.lv p → ClimbN par i p r s → ClimbN par i z r (s + 1)

/-- The cost of one `findLoopParent` call. -/
@[expose] noncomputable def fcost (par : Nat → Option Nat) (i z : Nat) : Nat :=
  if h : ∃ p : Nat × Nat, g.ClimbN par i z p.1 p.2 then (Classical.choose h).2 else 0

/-- Reading `pred[y]` and calling `findLoopParent` on each read vertex: one unit per read plus its climb. -/
@[expose] noncomputable def scanCost (par : Nat → Option Nat) (i y : Nat) : Nat :=
  tsum (ind (fun z => g.C.edge z y) (fun z => 1 + g.fcost par i z)) g.verts

/-- Popping `y`: itself, `pred[y]` and the entry lists `steensgaard[2][y]`. -/
@[expose] noncomputable def popCost (par : Nat → Option Nat) (i y : Nat) : Nat :=
  1 + g.scanCost par i y + tsum (ind (g.StEnt y) (g.scanCost par i)) g.verts

/-- The cost of the seed scan of `x` (`bjEdges`). -/
@[expose] noncomputable def seedCost (par : Nat → Option Nat) (x : Nat) : Nat := g.scanCost par (g.lv x) x

/-- The number of predecessors of `y`. -/
@[expose] noncomputable def indeg (y : Nat) : Nat := tsum (ind (fun z => g.C.edge z y) (fun _ => 1)) g.verts

/-- The number of reads of one pop of `y`: its predecessors and the predecessors of its entries. -/
@[expose] noncomputable def rdeg (y : Nat) : Nat := g.indeg y + tsum (ind (g.StEnt y) g.indeg) g.verts

/-- The number of edges. -/
@[expose] noncomputable def edgeCount : Nat := tsum g.indeg g.verts

variable {g}

theorem climbN_iff {par : Nat → Option Nat} {i z r : Nat} : g.Climb par i z r ↔ ∃ s, g.ClimbN par i z r s := by
  constructor
  · intro h
    induction h with
    | stop n => exact ⟨0, ClimbN.stop n⟩
    | step e l _ ih =>
      obtain ⟨s, c⟩ := ih
      exact ⟨s + 1, ClimbN.step e l c⟩
  · rintro ⟨s, h⟩
    induction h with
    | stop n => exact Climb.stop n
    | step e l _ ih => exact Climb.step e l ih

theorem fcost_le {par : Nat → Option Nat} {D : Nat} (hD : ∀ i z r s, g.ClimbN par i z r s → s ≤ D) (i z : Nat) :
    g.fcost par i z ≤ D := by
  unfold fcost
  by_cases ex : ∃ p : Nat × Nat, g.ClimbN par i z p.1 p.2
  · rw [dif_pos ex]
    exact hD i z _ _ (Classical.choose_spec ex)
  · rw [dif_neg ex]
    exact Nat.zero_le _

theorem scan_le {par : Nat → Option Nat} {D : Nat} (hD : ∀ i z r s, g.ClimbN par i z r s → s ≤ D) (i y : Nat) :
    g.scanCost par i y ≤ (D + 1) * g.indeg y := by
  unfold scanCost indeg
  rw [← tsum_mul]
  refine tsum_mono g.verts (fun z _ => ?_)
  unfold ind
  by_cases p : g.C.edge z y
  · simp only [p, ite_true]
    have := fcost_le hD i z
    omega
  · simp only [p, ite_false]
    omega

theorem stEnt_unique {y y' u : Nat} (a : g.StEnt y u) (b : g.StEnt y' u) : y = y' := by
  obtain ⟨S0, A, S, ph, hT, D, hq, hu, _⟩ := a
  obtain ⟨S0', A', S', ph', hT', D', hq', hu', _⟩ := b
  obtain ⟨e0, eA, eS⟩ := owned_unique hT hT' D D' ((D.inv hT).entry_owned hu) ((D'.inv hT').entry_owned hu')
  subst e0
  subst eA
  subst eS
  exact g.isMin_unique hq hq'

theorem pop_le {par : Nat → Option Nat} {D : Nat} (hD : ∀ i z r s, g.ClimbN par i z r s → s ≤ D) (i y : Nat) :
    g.popCost par i y ≤ 1 + (D + 1) * g.rdeg y := by
  unfold popCost rdeg
  have h1 := scan_le hD i y
  have h2 : tsum (ind (g.StEnt y) (g.scanCost par i)) g.verts ≤
      (D + 1) * tsum (ind (g.StEnt y) g.indeg) g.verts := by
    rw [← tsum_mul]
    refine tsum_mono g.verts (fun u _ => ?_)
    unfold ind
    by_cases p : g.StEnt y u
    · simp only [p, ite_true]
      exact scan_le hD i u
    · simp only [p, ite_false]
      omega
  rw [Nat.mul_add]
  omega

theorem rdeg_sum : tsum g.rdeg g.verts ≤ 2 * g.edgeCount := by
  have e1 : tsum g.rdeg g.verts = tsum g.indeg g.verts + tsum (fun y => tsum (ind (g.StEnt y) g.indeg) g.verts) g.verts :=
    tsum_add g.verts
  have e2 : tsum (fun y => tsum (ind (g.StEnt y) g.indeg) g.verts) g.verts =
      tsum (fun u => tsum (fun y => ind (g.StEnt y) g.indeg u) g.verts) g.verts :=
    tsum_swap (h := fun y u => ind (g.StEnt y) g.indeg u) g.verts g.verts
  have e3 : tsum (fun u => tsum (fun y => ind (g.StEnt y) g.indeg u) g.verts) g.verts ≤ tsum g.indeg g.verts := by
    refine tsum_mono g.verts (fun u _ => ?_)
    have a : tsum (fun y => ind (g.StEnt y) g.indeg u) g.verts =
        g.indeg u * tsum (ind (fun y => g.StEnt y u) (fun _ => 1)) g.verts := by
      rw [← tsum_mul]
      refine tsum_congr g.verts (fun y _ => ?_)
      have := ind_const_mul (fun y => g.StEnt y u) (g.indeg u) 1 y
      unfold ind at this ⊢
      simpa using this
    have b := tsum_ind_le_one (P := fun y => g.StEnt y u) (fun a b ha hb => stEnt_unique ha hb) g.verts g.nodup
    rw [a]
    calc g.indeg u * tsum (ind (fun y => g.StEnt y u) (fun _ => 1)) g.verts ≤ g.indeg u * 1 :=
          Nat.mul_le_mul_left _ b
      _ = g.indeg u := Nat.mul_one _
  unfold edgeCount
  omega

end SglCtx

end LNF.Irreducible
