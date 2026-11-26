module

public import LNF.Irreducible.SglConvR

public section

/-! Steensgaard's region recursion: cost (round M05, `irred:inline:steensgaard_recursion`, part 1).

Paper: "recursive SCC computation runs only inside outermost regions containing an irreducible header. Cost: O(n)
copy plus, per query, SCC work linear in the edges of an irreducibility-containing region at each nesting level of
the recursion, ...; the total is at most the loop-nesting depth times the number of edges inside such regions"
(FIXES I17, revision note: the per-call bound is linear, the total is depth times edges).

Computational model: the recursion of `SteenReg` makes one call per region.  A call on the region `S` runs the
cited linear-time SCC subroutine on the subgraph of `S` (after cutting the in-edges of its entries), finds the
entries of the child components among the edges inside `S`, and cuts them; its work is `κ·(|S| + e(S))` for the
subroutine's constant `κ` (symbolic, cited).  Calls are in bijection with headers (`hdrReg_unique`: the region
headed by `m` is unique), so the sum over calls is the sum over headers `m` of `callW m`.

* `callW_eq`: one call costs `|S| + e(S)` (before the constant `κ`), `e(S)` the edges inside `S`;
* `steen_total_cost`: the sum over all calls inside outermost regions that contain an `IRREDUCIBLE` header is at
  most `d·(n_I + e_I)`, `d` the nesting depth (the maximal number of calls whose region contains a vertex),
  `n_I`/`e_I` the vertices/edges inside such outermost regions; `d = n` always works (`steen_total_cost_depth`). -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem tsum_ind_one_eq_countP (P : Nat → Prop) :
    ∀ l : List Nat, tsum (ind P (fun _ => 1)) l = countP P l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    show ind P (fun _ => 1) a + tsum (ind P (fun _ => 1)) l = (if P a then 1 else 0) + countP P l
    rw [ih]
    rfl

namespace SglCtx
variable (g : SglCtx)

/-- An outermost region (a nontrivial SCC of the graph) that contains an `IRREDUCIBLE` header. -/
def IrrTop (S0 : Nat → Prop) : Prop := g.TopReg S0 ∧ ∃ h, S0 h ∧ g.IrrH h

/-- `S` is a call of the recursion inside an irreducibility-containing outermost region, headed by `m`. -/
def HdrReg (m : Nat) (S : Nat → Prop) : Prop :=
  ∃ S0 A ph, g.IrrTop S0 ∧ g.RegH S0 A S ph ∧ g.IsMin S m

/-- `v` lies in the call headed by `m`. -/
def In (m v : Nat) : Prop := ∃ S, g.HdrReg m S ∧ S v

/-- The work of the call headed by `m`: its vertices plus the edges inside its region. -/
noncomputable def callW (m : Nat) : Nat :=
  tsum (ind (g.In m) (fun _ => 1)) g.verts +
    tsum (fun u => tsum (ind (fun w => g.In m u ∧ g.In m w ∧ g.C.edge u w) (fun _ => 1)) g.verts) g.verts

/-- The total work of all calls (before the SCC constant `κ`). -/
noncomputable def totalW : Nat := tsum g.callW g.verts

/-- The number of calls whose region contains `v`. -/
noncomputable def nest (v : Nat) : Nat := tsum (ind (fun m => g.In m v) (fun _ => 1)) g.verts

/-- Vertices inside irreducibility-containing outermost regions. -/
noncomputable def irrN : Nat := tsum (ind (fun v => ∃ S0, g.IrrTop S0 ∧ S0 v) (fun _ => 1)) g.verts

/-- Edges inside irreducibility-containing outermost regions. -/
noncomputable def irrE : Nat :=
  tsum (fun u => tsum (ind (fun w => g.C.edge u w ∧ ∃ S0, g.IrrTop S0 ∧ S0 u ∧ S0 w) (fun _ => 1)) g.verts) g.verts

/-- The edges inside the region `S`. -/
noncomputable def edgesIn (S : Nat → Prop) : Nat :=
  tsum (fun u => tsum (ind (fun w => S u ∧ S w ∧ g.C.edge u w) (fun _ => 1)) g.verts) g.verts

variable {g}

/-- The region headed by `m` is unique: calls are in bijection with headers. -/
theorem hdrReg_unique {m : Nat} {S S' : Nat → Prop} (a : g.HdrReg m S) (b : g.HdrReg m S') : S = S' := by
  obtain ⟨S0, A, ph, ⟨hT, _⟩, D, hq⟩ := a
  obtain ⟨S0', A', ph', ⟨hT', _⟩, D', hq'⟩ := b
  obtain ⟨_, _, e⟩ := owned_unique hT hT' D D' (hdr_owned hT D hq) (hdr_owned hT' D' hq')
  exact e

/-- Every call has a header. -/
theorem hdrReg_exists {S0 A S : Nat → Prop} {ph : Option Nat} (hI : g.IrrTop S0) (D : g.RegH S0 A S ph) :
    ∃ m, g.HdrReg m S := by
  obtain ⟨q, hq⟩ := (D.inv hI.1).hdr_exists
  exact ⟨q, S0, A, ph, hI, D, hq⟩

/-- **One call costs `|S| + e(S)`** (times the cited SCC constant): linear in the edges of its region. -/
theorem callW_eq {m : Nat} {S : Nat → Prop} (h : g.HdrReg m S) : g.callW m = countP S g.verts + g.edgesIn S := by
  have e1 : ∀ v, g.In m v ↔ S v := fun v =>
    ⟨fun ⟨S', h', s⟩ => (hdrReg_unique h' h) ▸ s, fun s => ⟨S, h, s⟩⟩
  unfold callW edgesIn
  rw [tsum_ind_congr (fun _ => 1) g.verts e1, tsum_ind_one_eq_countP]
  congr 1
  refine tsum_congr g.verts (fun u _ => ?_)
  refine tsum_ind_congr (fun _ => 1) g.verts (fun w => ?_)
  rw [e1 u, e1 w]

theorem in_irr {m v : Nat} (h : g.In m v) : ∃ S0, g.IrrTop S0 ∧ S0 v := by
  obtain ⟨S, ⟨S0, A, ph, hI, D, _⟩, sv⟩ := h
  exact ⟨S0, hI, ((regH_down D).inv (RegInv.top hI.1)).2 v sv⟩

theorem in_irr2 {m u w : Nat} (h1 : g.In m u) (h2 : g.In m w) : ∃ S0, g.IrrTop S0 ∧ S0 u ∧ S0 w := by
  obtain ⟨S, hS, su⟩ := h1
  obtain ⟨S', hS', sw⟩ := h2
  have e := hdrReg_unique hS hS'
  subst e
  obtain ⟨S0, A, ph, hI, D, _⟩ := hS
  have sub := ((regH_down D).inv (RegInv.top hI.1)).2
  exact ⟨S0, hI, sub u su, sub w sw⟩

/-- **`steen_total_cost`.**  The total work of the recursion's calls inside irreducibility-containing outermost
regions is at most `d·(n_I + e_I)` when no vertex lies in more than `d` calls. -/
theorem steen_total_cost {d : Nat} (hd : ∀ v, g.nest v ≤ d) : g.totalW ≤ d * (g.irrN + g.irrE) := by
  unfold totalW callW
  rw [tsum_add]
  -- vertices
  have v1 : tsum (fun m => tsum (ind (g.In m) (fun _ => 1)) g.verts) g.verts ≤ d * g.irrN := by
    have sw := tsum_swap (h := fun m v => ind (g.In m) (fun _ => 1) v) g.verts g.verts
    rw [sw]
    unfold irrN
    rw [← tsum_mul]
    refine tsum_mono g.verts (fun v _ => ?_)
    by_cases hv : ∃ S0, g.IrrTop S0 ∧ S0 v
    · have : ind (fun v => ∃ S0, g.IrrTop S0 ∧ S0 v) (fun _ => 1) v = 1 := by
        unfold ind; simp only [hv, ite_true]
      rw [this]
      have h := hd v
      unfold nest at h
      have e : tsum (fun m => ind (g.In m) (fun _ => 1) v) g.verts =
          tsum (ind (fun m => g.In m v) (fun _ => 1)) g.verts := rfl
      rw [e]
      omega
    · have z : tsum (fun m => ind (g.In m) (fun _ => 1) v) g.verts = tsum (fun _ => 0) g.verts :=
        tsum_congr g.verts (fun m _ => by
          unfold ind
          have : ¬ g.In m v := fun h => hv (in_irr h)
          simp only [this, ite_false])
      rw [z, tsum_zero]
      exact Nat.zero_le _
  -- edges
  have e1 : tsum (fun m => tsum (fun u => tsum (ind (fun w => g.In m u ∧ g.In m w ∧ g.C.edge u w) (fun _ => 1))
      g.verts) g.verts) g.verts ≤ d * g.irrE := by
    have sw1 := tsum_swap
      (h := fun m u => tsum (ind (fun w => g.In m u ∧ g.In m w ∧ g.C.edge u w) (fun _ => 1)) g.verts) g.verts g.verts
    rw [sw1]
    unfold irrE
    rw [← tsum_mul]
    refine tsum_mono g.verts (fun u _ => ?_)
    have sw2 := tsum_swap
      (h := fun m w => ind (fun w => g.In m u ∧ g.In m w ∧ g.C.edge u w) (fun _ => 1) w) g.verts g.verts
    rw [sw2, ← tsum_mul]
    refine tsum_mono g.verts (fun w _ => ?_)
    by_cases hw : g.C.edge u w ∧ ∃ S0, g.IrrTop S0 ∧ S0 u ∧ S0 w
    · have : ind (fun w => g.C.edge u w ∧ ∃ S0, g.IrrTop S0 ∧ S0 u ∧ S0 w) (fun _ => 1) w = 1 := by
        unfold ind; exact if_pos hw
      rw [this]
      have h := hd u
      unfold nest at h
      have le : tsum (fun m => ind (fun w => g.In m u ∧ g.In m w ∧ g.C.edge u w) (fun _ => 1) w) g.verts ≤
          tsum (ind (fun m => g.In m u) (fun _ => 1)) g.verts :=
        tsum_mono g.verts (fun m _ => by
          unfold ind
          by_cases p : g.In m u ∧ g.In m w ∧ g.C.edge u w
          · have q : g.In m u := p.1
            rw [if_pos p, if_pos q]
            exact Nat.le_refl _
          · simp only [p, ite_false]; exact Nat.zero_le _)
      omega
    · have z : tsum (fun m => ind (fun w => g.In m u ∧ g.In m w ∧ g.C.edge u w) (fun _ => 1) w) g.verts =
          tsum (fun _ => 0) g.verts :=
        tsum_congr g.verts (fun m _ => by
          unfold ind
          have : ¬ (g.In m u ∧ g.In m w ∧ g.C.edge u w) := fun p => hw ⟨p.2.2, in_irr2 p.1 p.2.1⟩
          simp only [this, ite_false])
      rw [z, tsum_zero]
      exact Nat.zero_le _
  rw [Nat.mul_add]
  omega

theorem nest_le_n (v : Nat) : g.nest v ≤ g.verts.length := by
  unfold nest
  rw [← tsum_one]
  exact tsum_mono g.verts (fun m _ => by
    unfold ind
    by_cases p : g.In m v
    · simp only [p, ite_true]; exact Nat.le_refl _
    · simp only [p, ite_false]; exact Nat.zero_le _)

/-- With the unconditional depth `d = n`. -/
theorem steen_total_cost_depth : g.totalW ≤ g.verts.length * (g.irrN + g.irrE) :=
  steen_total_cost (fun v => nest_le_n v)

end SglCtx

end LNF.Irreducible
