module

public import LNF.Irreducible.LoopCollapseDominance

public section

/-! The expansion step of Ramalingam's reduction (`red:inline:reduction_dominators`).

`LoopCollapseDominance` proved the collapse step: dominance *by vertices outside* a loop region is read off
the collapsed graph.  This file proves the matching expansion step: for a loop region `R = LocalBody h`
(root `r` outside `T(h)`; every predecessor of a region vertex spanned from `r`, the reachable-state scope),
dominance **by a region vertex** `d` of a region vertex `v` is decided inside the region, from the region's
entry vertices only:

  `d` dominates `v` in `G`  iff  there is no walk inside `R`, starting at an entry vertex and avoiding `d`,
  that reaches `v`,

where an entry vertex is a region vertex with a predecessor outside the region.  The entry vertices are the
header's external predecessors' targets and the targets of the stored re-entry records (`entry_iff_records`),
so the maintained records are exactly the data the expansion consumes.  Together with `collapse_dominance`
(outside vertices) and `loop_entry_dominance` (the header and records), the collapse/expand reduction is
fully determined by the maintained state and the region. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- Walks inside the region `R` that start at an entry vertex and avoid `d`. -/
inductive AvoidEntry (E : Nat → Nat → Prop) (R Ent : Nat → Prop) (d : Nat) : Nat → Prop
  | start {e : Nat} : R e → Ent e → e ≠ d → AvoidEntry E R Ent d e
  | step {x y : Nat} : AvoidEntry E R Ent d x → E x y → R y → y ≠ d → AvoidEntry E R Ent d y

theorem avoid_tree (C : NConf Nat) {r d : Nat} (hdr : d ≠ r) :
    ∀ f, C.jungle.Anc r f → ¬ C.jungle.Anc d f → AvoidFrom r C.edge d f := by
  intro f hf
  induction hf with
  | refl => intro _; exact AvoidFrom.root hdr
  | @tail a b ha step ih =>
    intro nd
    have nda : ¬ C.jungle.Anc d a := fun h => nd (Reach.tail h step)
    refine AvoidFrom.step (ih nda) (C.real_tree_edges a b step) ?_
    intro e
    apply nd
    rw [← e]
    exact ancestor_refl' _ b

/-- **Expansion.**  For `d` and `v` in the loop region of `h`, a walk from the root to `v` avoiding `d`
exists iff a walk inside the region from an entry vertex to `v` avoiding `d` exists. -/
theorem expand_avoid (C : NConf Nat) {r h d v : Nat} (hr : ¬ C.jungle.Anc h r)
    (hd : LocalBody C.edge (C.jungle.Anc h) h d) (hv : LocalBody C.edge (C.jungle.Anc h) h v)
    (reach : ∀ f e, LocalBody C.edge (C.jungle.Anc h) h e → C.edge f e → C.jungle.Anc r f) :
    AvoidFrom r C.edge d v ↔
      AvoidEntry C.edge (LocalBody C.edge (C.jungle.Anc h) h)
        (fun e => ∃ f, C.edge f e ∧ ¬ LocalBody C.edge (C.jungle.Anc h) h f) d v := by
  have hrR : ¬ LocalBody C.edge (C.jungle.Anc h) h r := fun b => hr b.1
  have hdr : d ≠ r := fun e => hrR (e ▸ hd)
  constructor
  · have key : ∀ y, AvoidFrom r C.edge d y → LocalBody C.edge (C.jungle.Anc h) h y →
        AvoidEntry C.edge (LocalBody C.edge (C.jungle.Anc h) h)
          (fun e => ∃ f, C.edge f e ∧ ¬ LocalBody C.edge (C.jungle.Anc h) h f) d y := by
      intro y ay
      induction ay with
      | root _ => intro b; exact absurd b hrR
      | @step x y' hx e ne ih =>
        intro by'
        by_cases xR : LocalBody C.edge (C.jungle.Anc h) h x
        · exact AvoidEntry.step (ih xR) e by' ne
        · exact AvoidEntry.start by' ⟨x, e, xR⟩ ne
    exact fun av => key v av hv
  · intro ae
    clear hv
    induction ae with
    | @start e eR ent ned =>
      obtain ⟨f, ef, nf⟩ := ent
      have hf : C.jungle.Anc r f := reach f e eR ef
      have nAhf : ¬ C.jungle.Anc h f := (localBody_not_iff eR ef).mp nf
      have nAdf : ¬ C.jungle.Anc d f := fun a => nAhf (ancestor_trans' hd.1 a)
      exact AvoidFrom.step (avoid_tree C hdr f hf nAdf) ef ned
    | @step x y hx e yR ne ih => exact AvoidFrom.step ih e ne

/-- **Dominance by a region vertex is decided inside the region.** -/
theorem expand_dominance (C : NConf Nat) {r h d v : Nat} (hr : ¬ C.jungle.Anc h r)
    (hd : LocalBody C.edge (C.jungle.Anc h) h d) (hv : LocalBody C.edge (C.jungle.Anc h) h v)
    (reach : ∀ f e, LocalBody C.edge (C.jungle.Anc h) h e → C.edge f e → C.jungle.Anc r f) :
    DomFrom r C.edge d v ↔
      ¬ AvoidEntry C.edge (LocalBody C.edge (C.jungle.Anc h) h)
        (fun e => ∃ f, C.edge f e ∧ ¬ LocalBody C.edge (C.jungle.Anc h) h f) d v := by
  unfold DomFrom
  rw [expand_avoid C hr hd hv reach]

/-- **The entry vertices are the header and the stored records' targets.**  For a region vertex `e`, having
a predecessor outside the region means being `h` with an external predecessor, or carrying a record. -/
theorem entry_iff_records (C : NConf Nat) {h e : Nat} (he : LocalBody C.edge (C.jungle.Anc h) h e)
    (ent : Nat → Nat → Prop)
    (I3 : ∀ e f, ent e f ↔
      (e ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h e ∧ C.edge f e ∧ ¬ C.jungle.Anc h f)) :
    (∃ f, C.edge f e ∧ ¬ LocalBody C.edge (C.jungle.Anc h) h f) ↔
      ((e = h ∧ ∃ f, C.edge f h ∧ ¬ C.jungle.Anc h f) ∨ ∃ f, ent e f) := by
  constructor
  · rintro ⟨f, ef, nf⟩
    have np : ¬ C.jungle.Anc h f := (localBody_not_iff he ef).mp nf
    by_cases eh : e = h
    · subst eh
      exact Or.inl ⟨rfl, f, ef, np⟩
    · exact Or.inr ⟨f, (I3 e f).mpr ⟨eh, he, ef, np⟩⟩
  · rintro (⟨rfl, f, ef, np⟩ | ⟨f, hf⟩)
    · exact ⟨f, ef, (localBody_not_iff he ef).mpr np⟩
    · obtain ⟨_, _, ef, np⟩ := (I3 e f).mp hf
      exact ⟨f, ef, (localBody_not_iff he ef).mpr np⟩

end LNF.Irreducible
