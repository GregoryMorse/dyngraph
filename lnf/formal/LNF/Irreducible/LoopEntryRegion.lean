module

public import LNF.Irreducible.LoopEntryRecords

public section

/-! Outside dominators of a whole loop region come from the records (`irred:inline:dominance_limits`,
`irred:inline:dominator_procedure`).

The loop region `R_h = LocalBody C.edge (Anc h) h` of a header `h` is strongly connected inside itself: every
region vertex returns to `h` inside `T(h)` (by definition), and `h` reaches every region vertex along tree
edges, all of which stay in the region (`region_strong`).  Hence two region vertices have the *same*
dominators outside the region (`dom_region_same`), and by `LoopEntryRecords.records_dominance` those are the
common dominators of the header's external predecessors and the stored re-entry predecessors
(`records_dominance_region`).  This is the Ramalingam contraction the LNF-driven dominator procedure uses:
the immediate dominator of the region from outside is the nearest common dominator of the consulted
predecessor set, and it is read off the maintained records, not recomputed from the region's edges. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- Tree walks from `h` to a descendant stay inside `T(h)`. -/
theorem treeWalk_inside_hdr (C : NConf Nat) {h e : Nat} (he : C.jungle.Anc h e) :
    Reach (inside C.edge (C.jungle.Anc h)) h e := by
  induction he with
  | refl => exact Reach.refl
  | @tail p q hp edge ih =>
    exact Reach.tail ih ⟨hp, Reach.tail hp edge, C.real_tree_edges p q edge⟩

theorem regionPath_trans {E : Nat → Nat → Prop} {R : Nat → Prop} {x y z : Nat}
    (a : RegionPath E R x y) (b : RegionPath E R y z) : RegionPath E R x z := by
  induction a with
  | refl _ => exact b
  | step hx e _ ih => exact RegionPath.step hx e (ih b)

/-- **The loop region is strongly connected inside itself.** -/
theorem region_strong (C : NConf Nat) {h a b : Nat}
    (ha : LocalBody C.edge (C.jungle.Anc h) h a) (hb : LocalBody C.edge (C.jungle.Anc h) h b) :
    RegionPath C.edge (LocalBody C.edge (C.jungle.Anc h) h) a b := by
  have hh : LocalBody C.edge (C.jungle.Anc h) h h := ⟨ancestor_refl' _ h, Reach.refl⟩
  exact regionPath_trans (localBody_path ha.2 hh) (localBody_path (treeWalk_inside_hdr C hb.1) hb)

/-- Walking inside a region from either end keeps avoiding `d`, so a vertex outside the region dominates
one region vertex iff it dominates the other. -/
theorem dom_region_same {r : Nat} {E : Nat → Nat → Prop} {R : Nat → Prop} {d a b : Nat} (hd : ¬ R d)
    (ab : RegionPath E R a b) (ba : RegionPath E R b a) : DomFrom r E d a ↔ DomFrom r E d b :=
  ⟨fun h hb => h (avoidFrom_region_path hd hb ba), fun h ha => h (avoidFrom_region_path hd ha ab)⟩

/-- **Outside dominators of every region vertex are read off the records.**  Under the hypotheses of
`records_dominance`, a vertex `d` outside the loop region of `h` dominates *any* region vertex `v` iff it
dominates every external predecessor of `h` and every recorded re-entry predecessor. -/
theorem records_dominance_region (C : NConf Nat) {r h d v : Nat} (hr : ¬ C.jungle.Anc h r)
    (hd : ¬ LocalBody C.edge (C.jungle.Anc h) h d) (hv : LocalBody C.edge (C.jungle.Anc h) h v)
    (ent : Nat → List Nat)
    (I3 : ∀ e f, f ∈ ent e ↔
      (e ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h e ∧ C.edge f e ∧ ¬ C.jungle.Anc h f)) :
    DomFrom r C.edge d v ↔
      (∀ f, C.edge f h → ¬ C.jungle.Anc h f → DomFrom r C.edge d f) ∧
      (∀ e f, f ∈ ent e → DomFrom r C.edge d f) := by
  have hh : LocalBody C.edge (C.jungle.Anc h) h h := ⟨ancestor_refl' _ h, Reach.refl⟩
  rw [← records_dominance C hr hd ent I3]
  exact (dom_region_same hd (region_strong C hv hh) (region_strong C hh hv))

/-- The recomputed state: the same statement for every region vertex, unconditionally. -/
theorem recompute_dominance_region (C : NConf Nat) {verts O : List Nat}
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {r h d v : Nat} (hO : h ∈ O) (hr : ¬ C.jungle.Anc h r)
    (hd : ¬ LocalBody C.edge (C.jungle.Anc h) h d) (hv : LocalBody C.edge (C.jungle.Anc h) h v) :
    DomFrom r C.edge d v ↔
      (∀ f, C.edge f h → ¬ C.jungle.Anc h f → DomFrom r C.edge d f) ∧
      (∀ e f, f ∈ (recompute C verts O).ent h e → DomFrom r C.edge d f) :=
  records_dominance_region C hr hd hv ((recompute C verts O).ent h)
    ((fallback_invariants edgeIn parentIn memO sort).2.1.1 h hO)

end LNF.Irreducible
