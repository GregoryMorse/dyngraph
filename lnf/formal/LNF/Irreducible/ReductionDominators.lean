module

public import LNF.Irreducible.LoopExpandDominance
import LNF.Irreducible.LnfDomFacts
import LNF.Irreducible.SccCore

public section

/-! Ramalingam's reduction over the whole loop forest (round M08, `red:inline:reduction_dominators`).

`LoopCollapseDominance` proved the *collapse* step for one loop region and `LoopExpandDominance` the *expansion*
step for a region vertex deciding a region vertex.  This file iterates them over a whole family of nested loop
regions, innermost first, and adds the one case that neither step covers: dominance **by a region vertex of a
vertex outside the region** (an exit).

Per stage `(R, h)` of the chain (graph `E`, root `r ∉ R`, `R` strongly connected in `E`, `h ∈ R`, every predecessor
of a region vertex that lies outside `R` reached from `r` by a walk avoiding `R`), a pair `(d, y)` is decided as:

* `d ∉ R`: `d` dominates `y` in `E` iff it dominates `π y` in the collapsed graph (`collapse_dominance`), and the
  rest of the chain continues in the collapsed graph;
* `d ∈ R`, `y ∈ R`: `d` dominates `y` iff no walk inside `R` from an *entry vertex* avoids `d` and reaches `y`
  (`expand_dominance_gen`);
* `d ∈ R`, `y ∉ R`: `d` dominates `y` iff `y` is not reachable from `r` in the collapsed graph whose region node
  `h` keeps only the exits `x → u` of region vertices `x` that some entry walk reaches while avoiding `d`
  (`exit_avoid_iff`).

`DomRed` is exactly this recursion; after every loop is collapsed the base case is the dominance relation of the
final graph (for the reducible forest a DAG), from its edges.  **`reduction_dominators`** proves, for any
`Family` of regions (each stage valid; any two regions nested or disjoint, listed innermost first, no header of a
later region inside an earlier one), that `DomFrom r E d y ↔ DomRed r E steps d y` for *all* `d, y`; the stage
hypotheses are preserved by collapsing the first region (`family_cons`, using region shrinking so that later
regions never contain collapsed-away vertices).  **`forest_reduction_dominators`** discharges the family
hypotheses for the loop regions `LocalBody (Anc h) h` of a configuration, for any header list sorted by
decreasing preorder (the order of the marking collapse), from the reachable-state scope used by
`expand_dominance`.  `first_stage_records` states the first stage with the entry vertices read off the stored
re-entry records (`entry_iff_records`).  The artifact's per-operation harness (8,634 checked operations) is
evidence, under `irred:inline:dominator_procedure`, not part of this file. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- Walks from the root that stay outside the region `R`. -/
inductive OutsideFrom (r : Nat) (E : Nat → Nat → Prop) (R : Nat → Prop) : Nat → Prop
  | root : ¬ R r → OutsideFrom r E R r
  | step {x y : Nat} : OutsideFrom r E R x → E x y → ¬ R y → OutsideFrom r E R y

/-- Entry vertices of a region: those with a predecessor outside it. -/
abbrev EntryOf (E : Nat → Nat → Prop) (R : Nat → Prop) (e : Nat) : Prop := ∃ f, E f e ∧ ¬ R f

/-- The collapsed graph with the region node `h` keeping only the exits `x → u` that some entry walk reaches
while avoiding `d` (`d` a region vertex). -/
def exitEdge (E : Nat → Nat → Prop) (R : Nat → Prop) (h d : Nat) (a b : Nat) : Prop :=
  (a ≠ h ∧ collapseEdge E R h a b) ∨
    (a = h ∧ ∃ x, AvoidEntry E R (EntryOf E R) d x ∧ E x b ∧ ¬ R b)

section generic
variable {E : Nat → Nat → Prop} {R : Nat → Prop} {r h d : Nat}

theorem avoid_of_outside (hd : R d) {f : Nat} (o : OutsideFrom r E R f) : AvoidFrom r E d f := by
  induction o with
  | root hr => exact AvoidFrom.root (fun e => hr (by rw [← e]; exact hd))
  | @step x y _ ex hy ih => exact AvoidFrom.step ih ex (fun e => hy (by rw [e]; exact hd))

/-- A walk avoiding `d` that ends in the region is an entry walk inside the region. -/
theorem avoid_to_entry (hr : ¬ R r) {y : Nat} (ay : AvoidFrom r E d y) :
    R y → AvoidEntry E R (EntryOf E R) d y := by
  induction ay with
  | root _ => intro b; exact absurd b hr
  | @step x y' hx e ne ih =>
    intro hy
    by_cases xR : R x
    · exact AvoidEntry.step (ih xR) e hy ne
    · exact AvoidEntry.start hy ⟨x, e, xR⟩ ne

theorem entry_to_avoid (hd : R d)
    (outer : ∀ f e, R e → E f e → ¬ R f → OutsideFrom r E R f) {y : Nat}
    (ae : AvoidEntry E R (EntryOf E R) d y) : AvoidFrom r E d y := by
  induction ae with
  | @start e eR ent ned =>
    obtain ⟨f, ef, nf⟩ := ent
    exact AvoidFrom.step (avoid_of_outside hd (outer f e eR ef nf)) ef ned
  | @step x y' hx e yR ne ih => exact AvoidFrom.step ih e ne

/-- **Expansion, generic.**  Dominance by a region vertex of a region vertex is decided by entry walks. -/
theorem expand_dominance_gen (hd : R d) (hr : ¬ R r)
    (outer : ∀ f e, R e → E f e → ¬ R f → OutsideFrom r E R f) {v : Nat} (hv : R v) :
    DomFrom r E d v ↔ ¬ AvoidEntry E R (EntryOf E R) d v := by
  unfold DomFrom
  exact not_congr ⟨fun a => avoid_to_entry hr a hv, entry_to_avoid hd outer⟩

theorem collapseEdge_src_ne {a b : Nat} (ab : collapseEdge E R h a b) (hne : a ≠ h) : ¬ R a := by
  obtain ⟨x, y, _, hx, _⟩ := ab
  intro aR
  by_cases xR : R x
  · exact hne ((collapseMap_of_mem xR).symm.trans hx).symm
  · rw [collapseMap_of_not_mem xR] at hx
    exact xR (by rw [hx]; exact aR)

/-- **Exit.**  Dominance by a region vertex `d` of a vertex `y` outside the region is reachability in the
collapsed graph whose region node keeps only the exits reached by entry walks avoiding `d`. -/
theorem exit_avoid_iff (hh : R h) (hr : ¬ R r) (hd : R d)
    (outer : ∀ f e, R e → E f e → ¬ R f → OutsideFrom r E R f) {y : Nat} (hy : ¬ R y) :
    AvoidFrom r E d y ↔ Reach (exitEdge E R h d) r y := by
  constructor
  · intro ay
    have key : ∀ z, AvoidFrom r E d z → Reach (exitEdge E R h d) r (collapseMap R h z) := by
      intro z az
      induction az with
      | root _ => rw [collapseMap_of_not_mem hr]; exact Reach.refl
      | @step x z' hx e ne ih =>
        by_cases xR : R x
        · rw [collapseMap_of_mem xR] at ih
          by_cases zR : R z'
          · rw [collapseMap_of_mem zR]; exact ih
          · rw [collapseMap_of_not_mem zR]
            exact Reach.tail ih (Or.inr ⟨rfl, x, avoid_to_entry hr hx xR, e, zR⟩)
        · rw [collapseMap_of_not_mem xR] at ih
          have hxh : x ≠ h := fun q => xR (by rw [q]; exact hh)
          exact Reach.tail ih (Or.inl ⟨hxh, x, z', e, collapseMap_of_not_mem xR, rfl⟩)
    have := key y ay
    rwa [collapseMap_of_not_mem hy] at this
  · intro rc
    have key : ∀ a, Reach (exitEdge E R h d) r a → ¬ R a → AvoidFrom r E d a := by
      intro a ra
      induction ra with
      | refl => intro _; exact AvoidFrom.root (fun q => hr (by rw [← q]; exact hd))
      | @tail c a' hc edge ih =>
        intro naR
        have nad : a' ≠ d := fun q => naR (by rw [q]; exact hd)
        rcases edge with ⟨hne, x, y', exy, hx, hy'⟩ | ⟨hch, x, ax, exa, _⟩
        · have xnR : ¬ R x := fun xR => hne ((collapseMap_of_mem xR).symm.trans hx).symm
          have cx : x = c := (collapseMap_of_not_mem xnR).symm.trans hx
          have ynR : ¬ R y' := fun yR => naR (by rw [← hy', collapseMap_of_mem yR]; exact hh)
          have ya : y' = a' := (collapseMap_of_not_mem ynR).symm.trans hy'
          rw [← cx] at ih
          rw [← ya]
          rw [← ya] at nad
          exact AvoidFrom.step (ih xnR) exy nad
        · exact AvoidFrom.step (entry_to_avoid hd outer ax) exa nad
    exact key y rc hy

theorem collapseEdge_push {x y : Nat} (e : E x y) :
    collapseEdge E R h (collapseMap R h x) (collapseMap R h y) := ⟨x, y, e, rfl, rfl⟩

theorem regionPath_push {Rt Rt' : Nat → Prop} (hmap : ∀ c, Rt c → Rt' (collapseMap R h c)) {a b : Nat}
    (p : RegionPath E Rt a b) :
    RegionPath (collapseEdge E R h) Rt' (collapseMap R h a) (collapseMap R h b) := by
  induction p with
  | refl hx => exact RegionPath.refl (hmap _ hx)
  | @step x y z hx e _ ih => exact RegionPath.step (hmap _ hx) ⟨x, y, e, rfl, rfl⟩ ih

end generic

/-! ### Chains of nested regions -/

/-- A stage: a region and its header. -/
abbrev Step := (Nat → Prop) × Nat

/-- After collapsing a region `(R1, h1)`, later regions lose the collapsed-away vertices. -/
abbrev shrinkR (R1 : Nat → Prop) (h1 : Nat) (R : Nat → Prop) : Nat → Prop :=
  fun x => R x ∧ (x = h1 ∨ ¬ R1 x)

def shrinkStep (R1 : Nat → Prop) (h1 : Nat) (s : Step) : Step := (shrinkR R1 h1 s.1, s.2)

/-- One stage is valid: root outside, header inside, region strongly connected, outside predecessors reached
from the root avoiding the region. -/
structure StageOK (E : Nat → Nat → Prop) (r : Nat) (R : Nat → Prop) (h : Nat) : Prop where
  hh : R h
  hr : ¬ R r
  strong : ∀ a b, R a → R b → RegionPath E R a b
  outer : ∀ f e, R e → E f e → ¬ R f → OutsideFrom r E R f

/-- `s`'s region (listed earlier) is contained in `t`'s or disjoint from it, and `t`'s header is outside `s`. -/
def NestedIn (R1 : Nat → Prop) (t : Step) : Prop :=
  ¬ R1 t.2 ∧ ((∀ x, R1 x → t.1 x) ∨ (∀ x, R1 x → ¬ t.1 x))

/-- A family of regions listed innermost first. -/
structure Family (r : Nat) (E : Nat → Nat → Prop) (steps : List Step) : Prop where
  stages : ∀ s ∈ steps, StageOK E r s.1 s.2
  nested : steps.Pairwise (fun s t => NestedIn s.1 t)

section chain
variable {E : Nat → Nat → Prop} {r : Nat} {R1 : Nat → Prop} {h1 : Nat}

theorem push_mem (S1 : StageOK E r R1 h1) {t : Step} (N : NestedIn R1 t) {c : Nat} (hc : t.1 c) :
    shrinkR R1 h1 t.1 (collapseMap R1 h1 c) := by
  by_cases c1 : R1 c
  · rw [collapseMap_of_mem c1]
    refine ⟨?_, Or.inl rfl⟩
    rcases N.2 with sub | dis
    · exact sub h1 S1.hh
    · exact absurd hc (dis c c1)
  · rw [collapseMap_of_not_mem c1]
    exact ⟨hc, Or.inr c1⟩

theorem push_not_mem (S1 : StageOK E r R1 h1) {t : Step} (N : NestedIn R1 t) {c : Nat} (hc : ¬ t.1 c) :
    ¬ shrinkR R1 h1 t.1 (collapseMap R1 h1 c) := by
  by_cases c1 : R1 c
  · rw [collapseMap_of_mem c1]
    rintro ⟨ht, _⟩
    rcases N.2 with sub | dis
    · exact hc (sub c c1)
    · exact dis h1 S1.hh ht
  · rw [collapseMap_of_not_mem c1]
    exact fun ⟨a, _⟩ => hc a

theorem shrink_strong (S1 : StageOK E r R1 h1) {t : Step} (S2 : StageOK E r t.1 t.2) (N : NestedIn R1 t) :
    ∀ a b, shrinkR R1 h1 t.1 a → shrinkR R1 h1 t.1 b →
      RegionPath (collapseEdge E R1 h1) (shrinkR R1 h1 t.1) a b := by
  have fix : ∀ a, shrinkR R1 h1 t.1 a → collapseMap R1 h1 a = a := by
    intro a ha
    rcases ha.2 with e | n
    · rw [e]; exact collapseMap_of_mem S1.hh
    · exact collapseMap_of_not_mem n
  intro a b ha hb
  have p := regionPath_push (R := R1) (h := h1) (fun c hc => push_mem S1 N hc) (S2.strong a b ha.1 hb.1)
  rwa [fix a ha, fix b hb] at p

theorem shrink_outer (S1 : StageOK E r R1 h1) {t : Step} (S2 : StageOK E r t.1 t.2) (N : NestedIn R1 t) :
    ∀ f e, shrinkR R1 h1 t.1 e → collapseEdge E R1 h1 f e → ¬ shrinkR R1 h1 t.1 f →
      OutsideFrom r (collapseEdge E R1 h1) (shrinkR R1 h1 t.1) f := by
  intro f e he ce nf
  obtain ⟨x, y, exy, hx, hy⟩ := ce
  have ty : t.1 y := by
    by_cases y1 : R1 y
    · rcases N.2 with sub | dis
      · exact sub y y1
      · exfalso
        have : e = h1 := by rw [← hy, collapseMap_of_mem y1]
        exact dis h1 S1.hh (by rw [← this]; exact he.1)
    · have : y = e := (collapseMap_of_not_mem y1).symm.trans hy
      rw [this]; exact he.1
  have tx : ¬ t.1 x := fun tx => nf (by rw [← hx]; exact push_mem S1 N tx)
  have o := S2.outer x y ty exy tx
  have key : ∀ z, OutsideFrom r E t.1 z →
      OutsideFrom r (collapseEdge E R1 h1) (shrinkR R1 h1 t.1) (collapseMap R1 h1 z) := by
    intro z oz
    induction oz with
    | root hr' =>
      rw [collapseMap_of_not_mem S1.hr]
      exact OutsideFrom.root (fun ⟨a, _⟩ => hr' a)
    | @step a b _ eab nb ih =>
      exact OutsideFrom.step ih ⟨a, b, eab, rfl, rfl⟩ (push_not_mem S1 N nb)
  rw [← hx]
  exact key x o

theorem nested_shrink {s t : Step} (N : NestedIn s.1 t) :
    NestedIn (shrinkR R1 h1 s.1) (shrinkStep R1 h1 t) := by
  refine ⟨fun ⟨a, _⟩ => N.1 a, ?_⟩
  rcases N.2 with sub | dis
  · exact Or.inl (fun x ⟨a, c⟩ => ⟨sub x a, c⟩)
  · exact Or.inr (fun x ⟨a, _⟩ ⟨b, _⟩ => dis x a b)

/-- **Collapsing the innermost region keeps the family valid.** -/
theorem family_cons {rest : List Step} (F : Family r E ((R1, h1) :: rest)) :
    Family r (collapseEdge E R1 h1) (rest.map (shrinkStep R1 h1)) := by
  have S1 : StageOK E r R1 h1 := F.stages (R1, h1) (by simp)
  obtain ⟨N, hp⟩ := List.pairwise_cons.mp F.nested
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    have S2 : StageOK E r t.1 t.2 := F.stages t (List.mem_cons_of_mem _ ht)
    have Nt : NestedIn R1 t := N t ht
    exact ⟨⟨S2.hh, Or.inr Nt.1⟩, fun ⟨a, _⟩ => S2.hr a, shrink_strong S1 S2 Nt, shrink_outer S1 S2 Nt⟩
  · refine List.pairwise_map.mpr (hp.imp ?_)
    intro s t hst
    exact nested_shrink (R1 := R1) (h1 := h1) hst

end chain

/-- **Ramalingam's reduction as a recursion.**  Collapse the innermost region when `d` is outside it; decide inside
the region from entry walks when `d` and `y` are both in it; decide through the filtered collapsed graph when
`d` is in it and `y` is not; the base case is dominance in the fully collapsed graph. -/
noncomputable def DomRed (r : Nat) : (Nat → Nat → Prop) → List Step → Nat → Nat → Prop
  | E, [], d, y => DomFrom r E d y
  | E, (R, h) :: rest, d, y =>
      (¬ R d ∧ DomRed r (collapseEdge E R h) (rest.map (shrinkStep R h)) d (collapseMap R h y)) ∨
      (R d ∧ R y ∧ ¬ AvoidEntry E R (EntryOf E R) d y) ∨
      (R d ∧ ¬ R y ∧ ¬ Reach (exitEdge E R h d) r y)
termination_by _ steps _ _ => steps.length
decreasing_by simp

/-- **The whole-forest reduction theorem (generic).**  For every valid family of regions, dominance of every
vertex by every vertex is exactly what the reduction recursion decides. -/
theorem reduction_dominators (r : Nat) :
    ∀ (n : Nat) (E : Nat → Nat → Prop) (steps : List Step), steps.length = n → Family r E steps →
      ∀ d y, DomFrom r E d y ↔ DomRed r E steps d y := by
  intro n
  induction n with
  | zero =>
    intro E steps hl _ d y
    cases steps with
    | nil => rw [DomRed]
    | cons s t => simp at hl
  | succ n ih =>
    intro E steps hl F d y
    cases steps with
    | nil => simp at hl
    | cons s rest =>
      obtain ⟨R, h⟩ := s
      have S : StageOK E r R h := F.stages (R, h) (by simp)
      have F' := family_cons F
      have hl' : (rest.map (shrinkStep R h)).length = n := by
        simp at hl ⊢
        omega
      rw [DomRed]
      by_cases hd : R d
      · by_cases hy : R y
        · rw [expand_dominance_gen hd S.hr S.outer hy]
          simp [hd, hy]
        · have e : DomFrom r E d y ↔ ¬ Reach (exitEdge E R h d) r y := by
            unfold DomFrom
            exact not_congr (exit_avoid_iff S.hh S.hr hd S.outer hy)
          rw [e]
          simp [hd, hy]
      · have e := (collapse_dominance S.hh S.hr hd S.strong y).trans
          (ih _ _ hl' F' d (collapseMap R h y))
        rw [e]
        simp [hd]

/-! ### The forest of a configuration -/

/-- The loop regions of the headers `O` of a configuration, in the order of `O`. -/
def forestSteps (C : NConf Nat) (O : List Nat) : List Step :=
  O.map fun h => (LocalBody C.edge (C.jungle.Anc h) h, h)

/-- Tree walks from the root that stay outside `T(h)` avoid the loop region. -/
theorem outside_tree (C : NConf Nat) {r h : Nat} (hr : ¬ C.jungle.Anc h r) {f : Nat}
    (rf : C.jungle.Anc r f) (nf : ¬ C.jungle.Anc h f) :
    OutsideFrom r C.edge (LocalBody C.edge (C.jungle.Anc h) h) f := by
  induction rf with
  | refl => exact OutsideFrom.root (fun b => hr b.1)
  | @tail a b ha step ih =>
    have na : ¬ C.jungle.Anc h a := fun x => nf (Reach.tail x step)
    exact OutsideFrom.step (ih na) (C.real_tree_edges a b step) (fun lb => nf lb.1)

theorem reach_inside_mono {E : Nat → Nat → Prop} {P Q : Nat → Prop} (sub : ∀ x, P x → Q x) {a b : Nat}
    (w : Reach (inside E P) a b) : Reach (inside E Q) a b :=
  reach_mono (fun _ _ e => ⟨sub _ e.1, sub _ e.2.1, e.2.2⟩) w

/-- Nested or disjoint: for headers `a` before `b` in decreasing preorder, the region of `a` lies in the region
of `b` or misses it, and `b` is not in `a`'s region. -/
theorem region_nested (C : NConf Nat) {a b : Nat} (lt : C.jungle.pre (some b) < C.jungle.pre (some a)) :
    NestedIn (LocalBody C.edge (C.jungle.Anc a) a) (LocalBody C.edge (C.jungle.Anc b) b, b) := by
  have notA : ¬ C.jungle.Anc a b := fun ab => absurd (anc_pre_le C.jungle ab) (by omega)
  refine ⟨fun lb => notA lb.1, ?_⟩
  by_cases ex : ∃ x, LocalBody C.edge (C.jungle.Anc a) a x ∧ LocalBody C.edge (C.jungle.Anc b) b x
  · left
    obtain ⟨x, xa, xb⟩ := ex
    have ba : C.jungle.Anc b a := by
      rcases anc_comparable_nat C.jungle xa.1 xb.1 with h | h
      · exact absurd h notA
      · exact h
    intro y ya
    have yb : C.jungle.Anc b y := ancestor_trans' ba ya.1
    have toA := reach_inside_mono (E := C.edge) (fun z hz => ancestor_trans' ba hz) ya.2
    have ax := reach_inside_mono (E := C.edge) (fun z hz => ancestor_trans' ba hz)
      (treeWalk_inside_hdr C xa.1)
    exact ⟨yb, reach_trans toA (reach_trans ax xb.2)⟩
  · right
    intro y ya yb
    exact ex ⟨y, ya, yb⟩

theorem forest_family (C : NConf Nat) {r : Nat} (O : List Nat)
    (hr : ∀ h ∈ O, ¬ C.jungle.Anc h r)
    (reach : ∀ h ∈ O, ∀ f e, LocalBody C.edge (C.jungle.Anc h) h e → C.edge f e → C.jungle.Anc r f)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    Family r C.edge (forestSteps C O) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨h, hO, rfl⟩ := List.mem_map.mp hs
    exact ⟨⟨ancestor_refl' _ h, Reach.refl⟩, fun b => hr h hO b.1,
      fun a b ha hb => region_strong C ha hb,
      fun f e he ef nf => outside_tree C (hr h hO) (reach h hO f e he ef)
        ((localBody_not_iff he ef).mp nf)⟩
  · unfold forestSteps
    refine List.pairwise_map.mpr (sort.imp ?_)
    intro a b lt
    exact region_nested C lt

/-- **Ramalingam's reduction over the whole forest of a configuration.**  Collapsing the loop regions innermost
first (headers by decreasing preorder, as the marking collapse does), expanding each stage's region from its entry
vertices and exits, and taking dominance in the final graph decides `DomFrom r C.edge d y` for every pair. -/
theorem forest_reduction_dominators (C : NConf Nat) {r : Nat} (O : List Nat)
    (hr : ∀ h ∈ O, ¬ C.jungle.Anc h r)
    (reach : ∀ h ∈ O, ∀ f e, LocalBody C.edge (C.jungle.Anc h) h e → C.edge f e → C.jungle.Anc r f)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) (d y : Nat) :
    DomFrom r C.edge d y ↔ DomRed r C.edge (forestSteps C O) d y :=
  reduction_dominators r O.length C.edge (forestSteps C O) (by simp [forestSteps])
    (forest_family C O hr reach sort) d y

/-! ### The first stage read off the stored records -/

theorem avoidEntry_congr {E : Nat → Nat → Prop} {R : Nat → Prop} {Ent Ent' : Nat → Prop} {d : Nat}
    (same : ∀ e, R e → (Ent e ↔ Ent' e)) {v : Nat} :
    AvoidEntry E R Ent d v ↔ AvoidEntry E R Ent' d v := by
  constructor
  · intro a
    induction a with
    | @start e eR ent ned => exact AvoidEntry.start eR ((same e eR).mp ent) ned
    | @step x y _ e yR ne ih => exact AvoidEntry.step ih e yR ne
  · intro a
    induction a with
    | @start e eR ent ned => exact AvoidEntry.start eR ((same e eR).mpr ent) ned
    | @step x y _ e yR ne ih => exact AvoidEntry.step ih e yR ne

/-- **The first (innermost) stage, with entry vertices from the records.**  For region vertices `d, v` of the
loop of `h` (the first header of the list), dominance is decided by walks inside the region from `h` (when it has
an external predecessor) and from the vertices carrying a stored re-entry record. -/
theorem first_stage_records (C : NConf Nat) {r h d v : Nat} (hr : ¬ C.jungle.Anc h r)
    (hd : LocalBody C.edge (C.jungle.Anc h) h d) (hv : LocalBody C.edge (C.jungle.Anc h) h v)
    (reach : ∀ f e, LocalBody C.edge (C.jungle.Anc h) h e → C.edge f e → C.jungle.Anc r f)
    (ent : Nat → Nat → Prop)
    (I3 : ∀ e f, ent e f ↔
      (e ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h e ∧ C.edge f e ∧ ¬ C.jungle.Anc h f)) :
    DomFrom r C.edge d v ↔
      ¬ AvoidEntry C.edge (LocalBody C.edge (C.jungle.Anc h) h)
        (fun e => (e = h ∧ ∃ f, C.edge f h ∧ ¬ C.jungle.Anc h f) ∨ ∃ f, ent e f) d v := by
  rw [expand_dominance C hr hd hv reach]
  exact not_congr (avoidEntry_congr (fun e he => entry_iff_records C he ent I3))

end LNF.Irreducible
