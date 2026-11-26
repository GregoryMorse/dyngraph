module

public import LNF.Irreducible.LoopEntryRegion

public section

/-! The loop-collapse reduction for dominators (`red:inline:reduction_dominators`).

Ramalingam's reduction collapses a loop region to a single node, computes dominators of the resulting
graph, and expands through headers.  The part the maintained forest needs is the *collapse* step:
for a region `R` that is strongly connected inside itself, with header `h ∈ R` and root `r ∉ R`, let `π` map
every region vertex to `h` and fix all others, and let the collapsed graph have the edges `π x → π y`.
Then, for every `d` outside the region and every vertex `y`,

  `d` dominates `y` in `G`  iff  `d` dominates `π y` in the collapsed graph

(`collapse_dominance`).  In particular all region vertices have the dominators of `h` outside the region, and
dominance between vertices outside the region is unchanged by collapsing.  What the collapse does *not*
decide is dominance *by* region vertices (the expansion step, which needs the loop's own structure): that
is why the forest alone cannot determine the dominator tree (`DominanceLimits.lean`). -/

set_option autoImplicit false

namespace LNF.Irreducible

/-- The collapse map: region vertices go to the header `h`. -/
@[expose] noncomputable def collapseMap (R : Nat → Prop) (h : Nat) (v : Nat) : Nat :=
  open Classical in if R v then h else v

/-- The collapsed graph: an edge `π x → π y` for every edge `x → y`. -/
@[expose] def collapseEdge (E : Nat → Nat → Prop) (R : Nat → Prop) (h : Nat) (a b : Nat) : Prop :=
  ∃ x y, E x y ∧ collapseMap R h x = a ∧ collapseMap R h y = b

section
variable {E : Nat → Nat → Prop} {R : Nat → Prop} {h r d : Nat}

theorem collapseMap_of_mem {v : Nat} (hv : R v) : collapseMap R h v = h := by
  unfold collapseMap; simp [hv]

theorem collapseMap_of_not_mem {v : Nat} (hv : ¬ R v) : collapseMap R h v = v := by
  unfold collapseMap; simp [hv]

/-- Avoiding walks lift from the collapsed graph: every preimage of a reached node is reached. -/
theorem collapse_lift (hh : R h) (hr : ¬ R r) (hd : ¬ R d)
    (strong : ∀ a b, R a → R b → RegionPath E R a b) {a : Nat}
    (av : AvoidFrom r (collapseEdge E R h) d a) :
    ∀ y, collapseMap R h y = a → AvoidFrom r E d y := by
  induction av with
  | root hdr =>
    intro y hy
    have : y = r := by
      by_cases hyR : R y
      · rw [collapseMap_of_mem hyR] at hy; exact absurd (by rw [← hy]; exact hh) hr
      · rw [collapseMap_of_not_mem hyR] at hy; exact hy
    subst this
    exact AvoidFrom.root hdr
  | @step a b ha ab hb ih =>
    obtain ⟨x, y, exy, hx, hy⟩ := ab
    intro y' hy'
    have avx := ih x hx
    have yd : y ≠ d := by
      intro e
      subst e
      rw [collapseMap_of_not_mem hd] at hy
      exact hb hy.symm
    have avy : AvoidFrom r E d y := AvoidFrom.step avx exy yd
    by_cases hyR : R y
    · rw [collapseMap_of_mem hyR] at hy
      have hy'R : R y' := by
        by_cases hq : R y'
        · exact hq
        · rw [collapseMap_of_not_mem hq] at hy'
          exact absurd (by rw [hy', ← hy]; exact hh) hq
      exact avoidFrom_region_path hd avy (strong y y' hyR hy'R)
    · rw [collapseMap_of_not_mem hyR] at hy
      by_cases hq : R y'
      · rw [collapseMap_of_mem hq] at hy'
        exact absurd (by rw [hy, ← hy']; exact hh) hyR
      · rw [collapseMap_of_not_mem hq] at hy'
        have e : y' = y := hy'.trans hy.symm
        rw [e]; exact avy

/-- Avoiding walks map to the collapsed graph. -/
theorem collapse_push (hh : R h) (hr : ¬ R r) (hd : ¬ R d) {y : Nat}
    (av : AvoidFrom r E d y) : AvoidFrom r (collapseEdge E R h) d (collapseMap R h y) := by
  induction av with
  | root hdr =>
    rw [collapseMap_of_not_mem hr]
    exact AvoidFrom.root hdr
  | @step x y' hx exy hyd ih =>
    refine AvoidFrom.step ih ⟨x, y', exy, rfl, rfl⟩ ?_
    intro e
    by_cases hyR : R y'
    · rw [collapseMap_of_mem hyR] at e
      exact hd (e ▸ hh)
    · rw [collapseMap_of_not_mem hyR] at e
      exact hyd e

/-- **Collapse preserves dominance by vertices outside the region.** -/
theorem collapse_dominance (hh : R h) (hr : ¬ R r) (hd : ¬ R d)
    (strong : ∀ a b, R a → R b → RegionPath E R a b) (y : Nat) :
    DomFrom r E d y ↔ DomFrom r (collapseEdge E R h) d (collapseMap R h y) :=
  ⟨fun dom av => dom (collapse_lift hh hr hd strong av y rfl),
   fun dom av => dom (collapse_push hh hr hd av)⟩

end

/-- **For loop regions of an `NConf`:** a vertex outside the region of `h` dominates any region vertex
iff it dominates the collapsed region node, and dominates outside vertices as in the collapsed graph. -/
theorem collapse_dominance_region (C : NConf Nat) {r h d : Nat} (hr : ¬ C.jungle.Anc h r)
    (hd : ¬ LocalBody C.edge (C.jungle.Anc h) h d) (y : Nat) :
    DomFrom r C.edge d y ↔
      DomFrom r (collapseEdge C.edge (LocalBody C.edge (C.jungle.Anc h) h) h) d
        (collapseMap (LocalBody C.edge (C.jungle.Anc h) h) h y) :=
  collapse_dominance (ancestor_refl' _ h |> fun a => ⟨a, ReducibleFlow.Formal.Reach.refl⟩)
    (fun hr' => hr hr'.1) hd (fun a b ha hb => region_strong C ha hb) y

end LNF.Irreducible
