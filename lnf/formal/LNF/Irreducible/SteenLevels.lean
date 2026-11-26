module

public import LNF.Irreducible.SglDirect
import LNF.Irreducible.SteensgaardRecursion

public section

/-! Steensgaard regions and dominator levels (round M03, part 1: `SGL_PROOF_PLAN.md` section 5).

`SteenReg E r S0 A S` (`SteensgaardRecursion.lean`) is Steensgaard's region recursion; a region `S` is a
strongly connected component of the graph with the in-edges of the cut set `A` removed, and the children of
`S` are the non-trivial components after additionally cutting the entries of `S`.  This file proves, for a
rooted graph (`SglCtx`), the facts about regions that the Steensgaard-to-SGL converter needs:

* the region invariant `RegInv` (preserved by `steen_inv`): `S` is a component of the cut graph, avoids the
  cut set, and the cut-set vertices are no deeper than `S`;
* S0c `RegInv.edom`: no vertex of `S` strictly dominates an entry of `S`;
* S0d `RegInv.entry_le`/`entry_lev_eq`: every entry has the minimum dominator level of the region;
* S0a `RegInv.entry_iff`, `child_entry_external`: entries are the vertices with a predecessor outside the
  region (or the root), and a child region never contains the root;
* S0b `RegInv.hdr_entry`, `hdr_of_entries`: the preorder minimum of the region is an entry, so the header
  (the entry of least preorder) is the preorder minimum of the region;
* S1 `RegInv.child_level`, `top_level`: a region is contained in the level component of its header, and equals
  it exactly when the parent header is strictly higher in the dominator tree (or absent); in the same-level
  case the parent header lies in the component but not in the region;
* S1 converse `levelscc_is_region`: every level component with two vertices and a vertex of its own level
  is a region;
* S2 `RegInv.single_entry`: a single-entry level region is `{h}` plus the natural loop of `h`.

The recursion regards a self-loop vertex as a (one-vertex) region, as `SteenReg` does; the facts below do not
distinguish it. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### Path lemmas -/

/-- Split a path at the last vertex satisfying `P`: either it never enters `P`, or it ends with a `P`-free
path leaving the last `P` vertex. -/
theorem reach_last_hit {R : Nat → Nat → Prop} {P : Nat → Prop} {a b : Nat} (p : Reach R a b) :
    Reach (fun u v => R u v ∧ ¬ P v) a b ∨
      ∃ x, P x ∧ Reach R a x ∧ Reach (fun u v => R u v ∧ ¬ P v) x b := by
  induction p with
  | refl => exact Or.inl Reach.refl
  | @tail b c p' e ih =>
    by_cases pc : P c
    · exact Or.inr ⟨c, pc, Reach.tail p' e, Reach.refl⟩
    · rcases ih with h | ⟨x, px, h1, h2⟩
      · exact Or.inl (Reach.tail h ⟨e, pc⟩)
      · exact Or.inr ⟨x, px, h1, Reach.tail h2 ⟨e, pc⟩⟩

/-- A path either avoids `d` (after its start) or ends with a path leaving `d`. -/
theorem reach_avoid_or_reach {R : Nat → Nat → Prop} {d a b : Nat} (p : Reach R a b) :
    Reach (fun u v => R u v ∧ v ≠ d) a b ∨ Reach R d b := by
  induction p with
  | refl => exact Or.inl Reach.refl
  | @tail b c p' e ih =>
    by_cases cd : c = d
    · rw [cd]; exact Or.inr Reach.refl
    · rcases ih with h | h
      · exact Or.inl (Reach.tail h ⟨e, cd⟩)
      · exact Or.inr (Reach.tail h e)

theorem avoid_extend {r : Nat} {E : Nat → Nat → Prop} {d x y : Nat} (hx : AvoidFrom r E d x)
    (p : Reach (fun u v => E u v ∧ v ≠ d) x y) : AvoidFrom r E d y := by
  induction p with
  | refl => exact hx
  | @tail b c _ e ih => exact AvoidFrom.step ih e.1 e.2

/-- Paths between members of a strongly connected set stay in the set. -/
theorem reach_in_scc {R : Nat → Nat → Prop} {S : Nat → Prop} {c : Nat}
    (hS : ∀ v, S v ↔ SccIn R c v) {a b : Nat} (ha : S a) (hb : S b) (p : Reach R a b) :
    Reach (inside R S) a b := by
  revert hb
  induction p with
  | refl => intro _; exact Reach.refl
  | @tail b' c' p' e ih =>
    intro hc
    have hb' : S b' := by
      have h1 := (hS a).1 ha
      have h2 := (hS c').1 hc
      exact (hS b').2 ⟨reach_trans h1.1 p', reach_trans (Reach.tail Reach.refl e) h2.2⟩
    exact Reach.tail (ih hb') ⟨hb', hc, e⟩

theorem avoidFrom_ne {r : Nat} {E : Nat → Nat → Prop} {d x : Nat} (h : AvoidFrom r E d x) : x ≠ d := by
  cases h with
  | root hne => exact fun e => hne e.symm
  | step _ _ ne => exact ne

theorem tree_parent {J : NJungle Nat} {r v : Nat} (h : Reach J.realTreeEdge r v) (ne : v ≠ r) :
    ∃ p, J.realTreeEdge p v := by
  cases h with
  | refl => exact absurd rfl ne
  | tail _ step => exact ⟨_, step⟩

namespace SglCtx
variable (g : SglCtx)

/-! ### Regions -/

/-- A top region: a non-trivial strongly connected component of the whole graph, containing a listed vertex. -/
@[expose] def TopReg (S0 : Nat → Prop) : Prop :=
  ∃ c0, c0 ∈ g.verts ∧ S0 c0 ∧ (∀ v, S0 v ↔ SccIn g.C.edge c0 v) ∧ Nontriv g.C.edge S0

/-- A Steensgaard region of the whole graph, with its cut set. -/
@[expose] def Reg (A S : Nat → Prop) : Prop := ∃ S0, g.TopReg S0 ∧ SteenReg g.C.edge g.r S0 A S

/-- The region invariant. -/
structure RegInv (A S : Nat → Prop) : Prop where
  scc : ∃ c, S c ∧ ∀ v, S v ↔ SccIn (cutE g.C.edge A) c v
  nt : Nontriv (cutE g.C.edge A) S
  disj : ∀ v, S v → ¬ A v
  vs : ∀ v, S v → v ∈ g.verts
  edom : ∀ d e, S d → Entries (cutE g.C.edge A) g.r S e → ¬ (d ≠ e ∧ g.Dm d e)
  levA : ∀ a v, A a → S v → g.lv a ≤ g.lv v

variable {g}
variable {A S : Nat → Prop}

/-! ### Basic facts -/

theorem RegInv.entry_iff (h : g.RegInv A S) {e : Nat} :
    Entries (cutE g.C.edge A) g.r S e ↔ S e ∧ (e = g.r ∨ ∃ f, ¬ S f ∧ g.C.edge f e) := by
  constructor
  · rintro ⟨se, c⟩
    exact ⟨se, c.imp id (fun ⟨f, nf, ef⟩ => ⟨f, nf, ef.1⟩)⟩
  · rintro ⟨se, c⟩
    exact ⟨se, c.imp id (fun ⟨f, nf, ef⟩ => ⟨f, nf, ef, h.disj e se⟩)⟩

/-- Paths between two vertices of a region stay in the region. -/
theorem RegInv.path (h : g.RegInv A S) {a b : Nat} (ha : S a) (hb : S b) :
    Reach (inside g.C.edge S) a b := by
  obtain ⟨c, cS, hS⟩ := h.scc
  have p : Reach (cutE g.C.edge A) a b := reach_trans ((hS a).1 ha).2 ((hS b).1 hb).1
  exact reach_mono (fun u v e => ⟨e.1, e.2.1, e.2.2.1⟩) (reach_in_scc hS ha hb p)

/-- S0d.  An entry has the least dominator level of the region. -/
theorem RegInv.entry_le (h : g.RegInv A S) {e v : Nat} (he : Entries (cutE g.C.edge A) g.r S e)
    (hv : S v) : g.lv e ≤ g.lv v := by
  change lev g.C.edge g.r g.verts e ≤ lev g.C.edge g.r g.verts v
  unfold lev
  refine countP_mono_mem g.verts (fun d _ hp => ?_)
  obtain ⟨dne, dom⟩ := hp
  have dS : ¬ S d := fun sd => h.edom d e sd he ⟨dne, dom⟩
  refine ⟨fun e' => dS (e' ▸ hv), fun av => ?_⟩
  have p : Reach (fun u w => g.C.edge u w ∧ w ≠ d) v e :=
    reach_mono (fun u w t => ⟨t.2.2, fun wd => dS (wd ▸ t.2.1)⟩) (h.path hv he.1)
  exact dom (avoid_extend av p)

theorem RegInv.entry_lev_eq (h : g.RegInv A S) {e e' : Nat} (he : Entries (cutE g.C.edge A) g.r S e)
    (he' : Entries (cutE g.C.edge A) g.r S e') : g.lv e = g.lv e' :=
  Nat.le_antisymm (h.entry_le he he'.1) (h.entry_le he' he.1)

/-- Every vertex reached from the root and in `S` yields an entry of `S`. -/
theorem exists_entry_aux {E : Nat → Nat → Prop} {r : Nat} {S : Nat → Prop} {y : Nat}
    (p : Reach E r y) (hy : S y) : ∃ e, S e ∧ (e = r ∨ ∃ f, ¬ S f ∧ E f e) := by
  revert hy
  induction p with
  | refl => intro hy; exact ⟨_, hy, Or.inl rfl⟩
  | @tail b c p' e ih =>
    intro hc
    by_cases sb : S b
    · exact ih sb
    · exact ⟨c, hc, Or.inr ⟨b, sb, e⟩⟩

theorem RegInv.exists_entry (h : g.RegInv A S) : ∃ e, Entries (cutE g.C.edge A) g.r S e := by
  obtain ⟨c, cS, _⟩ := h.scc
  obtain ⟨e, es, he⟩ := exists_entry_aux ((g.mem c).1 (h.vs c cS)) cS
  exact ⟨e, h.entry_iff.2 ⟨es, he⟩⟩

/-- S0b.  The preorder minimum of a region is one of its entries. -/
theorem RegInv.minpre_entry (h : g.RegInv A S) {m : Nat} (hm : S m)
    (hmin : ∀ v, S v → g.prn m ≤ g.prn v) : Entries (cutE g.C.edge A) g.r S m := by
  refine h.entry_iff.2 ⟨hm, ?_⟩
  by_cases mr : m = g.r
  · exact Or.inl mr
  · right
    have mv : m ∈ g.verts := h.vs m hm
    obtain ⟨p, step⟩ := tree_parent (g.anc m mv) mr
    have ep : g.C.edge p m := g.C.real_tree_edges p m step
    have lt : g.prn p < g.prn m := by
      have := g.C.jungle.parent_strict m
      unfold NJungle.realTreeEdge at step
      rw [step] at this
      exact this
    refine ⟨p, fun sp => ?_, ep⟩
    have := hmin p sp
    omega

theorem RegInv.exists_min (h : g.RegInv A S) : ∃ m, S m ∧ ∀ v, S v → g.prn m ≤ g.prn v := by
  obtain ⟨c, cS, _⟩ := h.scc
  exact LNF.Irreducible.exists_min g.prn S (g.prn c) c cS rfl

/-- The header (the entry of least preorder) is the preorder minimum of the region. -/
theorem RegInv.hdr_of_entries (h : g.RegInv A S) {q : Nat} (hq : Entries (cutE g.C.edge A) g.r S q)
    (hmin : ∀ e, Entries (cutE g.C.edge A) g.r S e → g.prn q ≤ g.prn e) : g.IsMin S q := by
  obtain ⟨m, mS, mmin⟩ := h.exists_min
  have me := h.minpre_entry mS mmin
  have h1 := hmin m me
  have h2 := mmin q hq.1
  exact ⟨hq.1, fun v hv => Nat.le_trans h1 (mmin v hv)⟩

theorem RegInv.hdr_entry (h : g.RegInv A S) {q : Nat} (hq : g.IsMin S q) :
    Entries (cutE g.C.edge A) g.r S q := h.minpre_entry hq.1 hq.2

theorem RegInv.hdr_exists (h : g.RegInv A S) : ∃ q, g.IsMin S q := by
  obtain ⟨m, mS, mmin⟩ := h.exists_min
  exact ⟨m, mS, mmin⟩

/-! ### The region invariant is preserved -/

theorem RegInv.top {S0 : Nat → Prop} (hT : g.TopReg S0) : g.RegInv (fun _ => False) S0 := by
  obtain ⟨c0, c0m, c0S, hscc, nt⟩ := hT
  have hE : ∀ a b, g.C.edge a b ↔ cutE g.C.edge (fun _ => False) a b :=
    fun a b => ⟨fun e => ⟨e, fun f => f⟩, fun e => e.1⟩
  have hSc : ∀ v, S0 v ↔ SccIn (cutE g.C.edge (fun _ => False)) c0 v :=
    fun v => (hscc v).trans (scc_congr hE c0 v)
  refine ⟨⟨c0, c0S, hSc⟩, (nontriv_congr hE (fun _ => Iff.rfl)).1 nt, fun _ _ a => a, ?_, ?_, ?_⟩
  · intro v hv
    exact g.mem_of_reach c0m ((hscc v).1 hv).1
  · intro d e dS he ⟨dne, dom⟩
    obtain ⟨eS, hcase⟩ := he
    rcases hcase with er | ⟨f, nf, ef⟩
    · apply dom
      rw [er]
      exact AvoidFrom.root (by rw [← er]; exact dne)
    · have fv : f ∈ g.verts := g.predc f e ef.1 (g.mem_of_reach c0m ((hscc e).1 eS).1)
      by_cases av : AvoidFrom g.r g.C.edge d f
      · exact dom (AvoidFrom.step av ef.1 (fun e' => dne e'.symm))
      · have dd : DomFrom g.r g.C.edge d f := av
        have p : Reach g.C.edge d f :=
          reach_of_inside (reach_inside_dom ((g.mem f).1 fv) dd)
        apply nf
        have sd := (hscc d).1 dS
        have se := (hscc e).1 eS
        exact (hscc f).2 ⟨reach_trans sd.1 p, reach_trans (Reach.tail Reach.refl ef.1) se.2⟩
  · intro a v av
    exact av.elim

/-- A child region is contained in its parent. -/
theorem RegInv.child_sub (h : g.RegInv A S) {A' S' : Nat → Prop} {c : Nat} (hc : S c)
    (hA' : ∀ x, A' x ↔ (A x ∨ Entries (cutE g.C.edge A) g.r S x))
    (hS' : ∀ v, S' v ↔ SccIn (cutE g.C.edge A') c v) : ∀ v, S' v → S v := by
  obtain ⟨c0, c0S, hS⟩ := h.scc
  intro v hv
  have := scc_mono (fun a b e => cut_mono (fun q hq => (hA' q).2 (Or.inl hq)) a b e) ((hS' v).1 hv)
  exact (hS v).2 (scc_trans ((hS c).1 hc) this)

/-- **The child step preserves the invariant** (S0a, S0c, S0d are used on the parent). -/
theorem RegInv.child (h : g.RegInv A S) {A' S' : Nat → Prop} {c : Nat} (hc : S c)
    (hA' : ∀ x, A' x ↔ (A x ∨ Entries (cutE g.C.edge A) g.r S x))
    (hS' : ∀ v, S' v ↔ SccIn (cutE g.C.edge A') c v) (nt : Nontriv (cutE g.C.edge A') S') :
    g.RegInv A' S' := by
  obtain ⟨c0, c0S, hS⟩ := h.scc
  have sc' : S' c := (hS' c).2 (scc_refl _ c)
  have sub := h.child_sub hc hA' hS'
  have disj : ∀ v, S' v → ¬ A' v := by
    intro v hv av
    have vc : v = c := (cut_target ((hS' v).1 hv).1).resolve_right (fun n => n av)
    have cA : A' c := by rw [← vc]; exact av
    have onlyc : ∀ a, S' a → a = c := by
      intro a ha
      exact ((cut_target ((hS' a).1 ha).2).resolve_right (fun n => n cA)).symm
    rcases nt with ⟨a, b, sa, sb, ne⟩ | ⟨a, sa, ea⟩
    · exact ne ((onlyc a sa).trans (onlyc b sb).symm)
    · have ac := onlyc a sa
      have : A' a := by rw [ac]; exact cA
      exact ea.2 this
  have eps : ∀ e, Entries (cutE g.C.edge A) g.r S e → A' e := fun e he => (hA' e).2 (Or.inr he)
  refine ⟨⟨c, sc', hS'⟩, nt, disj, fun v hv => h.vs v (sub v hv), ?_, ?_⟩
  · intro d e hd he ⟨dne, dom⟩
    obtain ⟨eS', hcase⟩ := he
    rcases hcase with er | ⟨f, nf, ef⟩
    · apply dom
      rw [er]
      exact AvoidFrom.root (by rw [← er]; exact dne)
    · have eS : S e := sub e eS'
      have eA : ¬ A e := h.disj e eS
      have eA' : ¬ A' e := disj e eS'
      have fS : S f := Classical.byContradiction fun nfS =>
        eA' (eps e ⟨eS, Or.inr ⟨f, nfS, ef.1, eA⟩⟩)
      have hfnot : ∀ w, S' w → Reach (cutE g.C.edge A') w f → False := by
        intro w hw p
        apply nf
        have sw := (hS' w).1 hw
        have se := (hS' e).1 eS'
        exact (hS' f).2 ⟨reach_trans sw.1 p, reach_trans (Reach.tail Reach.refl ef) se.2⟩
      have Q : Reach (cutE g.C.edge A) e f := reach_trans ((hS e).1 eS).2 ((hS f).1 fS).1
      rcases reach_last_hit (P := Entries (cutE g.C.edge A) g.r S) Q with L | ⟨x, px, _, R⟩
      · have L' : Reach (cutE g.C.edge A') e f :=
          reach_mono (fun u v t => ⟨t.1.1, fun av => ((hA' v).1 av).elim t.1.2 t.2⟩) L
        exact hfnot e eS' L'
      · have R' : Reach (cutE g.C.edge A') x f :=
          reach_mono (fun u v t => ⟨t.1.1, fun av => ((hA' v).1 av).elim t.1.2 t.2⟩) R
        have xA' : A' x := eps x px
        have dne' : d ≠ x := fun e' => disj d hd (by rw [e']; exact xA')
        have av : AvoidFrom g.r g.C.edge d x := Classical.byContradiction fun nav =>
          h.edom d x (sub d hd) px ⟨dne', nav⟩
        rcases reach_avoid_or_reach (d := d) R' with L2 | L2
        · have L3 : Reach (fun u v => g.C.edge u v ∧ v ≠ d) x f :=
            reach_mono (fun u v t => ⟨t.1.1, t.2⟩) L2
          exact dom (AvoidFrom.step (avoid_extend av L3) ef.1 (fun e' => dne e'.symm))
        · exact hfnot d hd L2
  · intro a v ha hv
    rcases (hA' a).1 ha with ha | ha
    · exact h.levA a v ha (sub v hv)
    · exact h.entry_le ha (sub v hv)

theorem steen_inv {S0 : Nat → Prop} (hT : g.TopReg S0) {A S : Nat → Prop}
    (h : SteenReg g.C.edge g.r S0 A S) : g.RegInv A S := by
  induction h with
  | top => exact RegInv.top hT
  | @child A S c S' hreg hc hS' nt ih => exact ih.child hc (fun _ => Iff.rfl) hS' nt

theorem Reg.inv {A S : Nat → Prop} (h : g.Reg A S) : g.RegInv A S := by
  obtain ⟨S0, hT, hr⟩ := h
  exact steen_inv hT hr

/-! ### S0a: entries and the root -/

/-- A child region does not contain the root, so each of its entries has a predecessor outside it. -/
theorem RegInv.child_entry_external (h : g.RegInv A S) {A' S' : Nat → Prop} {c : Nat} (hc : S c)
    (hA' : ∀ x, A' x ↔ (A x ∨ Entries (cutE g.C.edge A) g.r S x))
    (hS' : ∀ v, S' v ↔ SccIn (cutE g.C.edge A') c v) (nt : Nontriv (cutE g.C.edge A') S')
    {e : Nat} (he : Entries (cutE g.C.edge A') g.r S' e) : ∃ f, ¬ S' f ∧ g.C.edge f e := by
  have h' := h.child hc hA' hS' nt
  rcases (h'.entry_iff.1 he).2 with er | hf
  · exfalso
    have eS : S e := h.child_sub hc hA' hS' e he.1
    have : Entries (cutE g.C.edge A) g.r S e := h.entry_iff.2 ⟨eS, Or.inl er⟩
    exact h'.disj e he.1 ((hA' e).2 (Or.inr this))
  · exact hf

/-! ### S1: regions and level components -/

/-- The part of a region below a component: if the header of the region and the region lie in `S`, the paths of
a level component avoid the cut set. -/
theorem RegInv.child_level (h : g.RegInv A S) {A' S' : Nat → Prop} {c : Nat} (hc : S c)
    (hA' : ∀ x, A' x ↔ (A x ∨ Entries (cutE g.C.edge A) g.r S x))
    (hS' : ∀ v, S' v ↔ SccIn (cutE g.C.edge A') c v) (nt : Nontriv (cutE g.C.edge A') S')
    {q hh : Nat} (hq : g.IsMin S q) (hhh : g.IsMin S' hh) :
    g.lv q ≤ g.lv hh ∧ (∀ v, S' v → g.Cmp (g.lv hh) hh v) ∧
      (g.lv q < g.lv hh → ∀ v, g.Cmp (g.lv hh) hh v → S' v) ∧
      (g.lv q = g.lv hh → g.Cmp (g.lv hh) hh q ∧ ¬ S' q) := by
  have h' := h.child hc hA' hS' nt
  have sub := h.child_sub hc hA' hS'
  have qe := h.hdr_entry hq
  have he := h'.hdr_entry hhh
  have hhS' : S' hh := hhh.1
  have hhS : S hh := sub hh hhS'
  refine ⟨h.entry_le qe hhS, ?_, ?_, ?_⟩
  · intro v hv
    have hl : ∀ w, S' w → g.lv hh ≤ g.lv w := fun w hw => h'.entry_le he hw
    have p1 := h'.path hhS' hv
    have p2 := h'.path hv hhS'
    exact ⟨hl hh hhS', hl v hv,
      reach_mono (fun a b t => ⟨hl a t.1, hl b t.2.1, t.2.2⟩) p1,
      reach_mono (fun a b t => ⟨hl a t.1, hl b t.2.1, t.2.2⟩) p2⟩
  · intro lt v cv
    have hlow : ∀ a, A' a → g.lv a ≤ g.lv q := by
      intro a ha
      rcases (hA' a).1 ha with ha | ha
      · exact h.levA a q ha hq.1
      · exact h.entry_le ha hq.1
    have inC : ∀ a b, inside g.C.edge (GE g.C.edge g.r g.verts (g.lv hh)) a b →
        cutE g.C.edge A' a b := by
      intro a b t
      refine ⟨t.2.2, fun ab => ?_⟩
      have h1 : g.lv hh ≤ g.lv b := t.2.1
      have h2 := hlow b ab
      omega
    have p1 : Reach (cutE g.C.edge A') hh v := reach_mono inC cv.2.2.1
    have p2 : Reach (cutE g.C.edge A') v hh := reach_mono inC cv.2.2.2
    exact (hS' v).2 (scc_trans ((hS' hh).1 hhS') ⟨p1, p2⟩)
  · intro eq
    have hl : ∀ w, S w → g.lv hh ≤ g.lv w := fun w hw => eq ▸ h.entry_le qe hw
    have p1 := h.path hhS hq.1
    have p2 := h.path hq.1 hhS
    refine ⟨⟨hl hh hhS, hl q hq.1,
      reach_mono (fun a b t => ⟨hl a t.1, hl b t.2.1, t.2.2⟩) p1,
      reach_mono (fun a b t => ⟨hl a t.1, hl b t.2.1, t.2.2⟩) p2⟩, ?_⟩
    intro qS'
    exact h'.disj q qS' ((hA' q).2 (Or.inr qe))

/-- A top region is the level component of its header. -/
theorem RegInv.top_level {S0 : Nat → Prop} (hT : g.TopReg S0) {hh : Nat} (hhh : g.IsMin S0 hh) :
    (∀ v, S0 v → g.Cmp (g.lv hh) hh v) ∧ ∀ v, g.Cmp (g.lv hh) hh v → S0 v := by
  have h := RegInv.top hT
  have he := h.hdr_entry hhh
  obtain ⟨c0, c0m, c0S, hscc, _⟩ := hT
  constructor
  · intro v hv
    have hl : ∀ w, S0 w → g.lv hh ≤ g.lv w := fun w hw => h.entry_le he hw
    have p1 := h.path hhh.1 hv
    have p2 := h.path hv hhh.1
    exact ⟨hl hh hhh.1, hl v hv,
      reach_mono (fun a b t => ⟨hl a t.1, hl b t.2.1, t.2.2⟩) p1,
      reach_mono (fun a b t => ⟨hl a t.1, hl b t.2.1, t.2.2⟩) p2⟩
  · intro v cv
    have s := (hscc hh).1 hhh.1
    exact (hscc v).2 ⟨reach_trans s.1 (reach_of_inside cv.2.2.1),
      reach_trans (reach_of_inside cv.2.2.2) s.2⟩

/-- A path between members of a level component stays in the component. -/
theorem cmp_path {j v x y : Nat} (cx : g.Cmp j v x) (cy : g.Cmp j v y) :
    Reach (inside g.C.edge (g.Cmp j v)) x y := by
  have p := sccJ_path_inside (r := g.r) (verts := g.verts) cx.2.1
    (sccJ_trans (sccJ_symm cx) cy).2.2.1 (sccJ_trans (sccJ_symm cy) cx).2.2.1
  exact reach_mono (fun a b t => ⟨sccJ_trans cx t.1, sccJ_trans cx t.2.1, t.2.2⟩) p

/-- **S1 converse.**  Every level component with two vertices and a vertex of its own level is a region. -/
theorem levelscc_is_region {j v : Nat} (hv : v ∈ g.verts)
    (two : ∃ a b, g.Cmp j v a ∧ g.Cmp j v b ∧ a ≠ b)
    (lvl : ∃ n0, g.lv n0 = j ∧ g.Cmp j v n0) :
    ∃ A S, g.Reg A S ∧ ∀ w, S w ↔ g.Cmp j v w := by
  obtain ⟨n0, n0l, n0c⟩ := lvl
  have cvv : g.Cmp j v v := sccJ_refl n0c.1
  have sub0 : ∀ w, g.Cmp j v w → SccIn g.C.edge v w :=
    fun w cw => ⟨reach_of_inside cw.2.2.1, reach_of_inside cw.2.2.2⟩
  have hT : g.TopReg (fun w => SccIn g.C.edge v w) := by
    refine ⟨v, hv, scc_refl _ v, fun w => Iff.rfl, ?_⟩
    obtain ⟨a, b, ca, cb, ne⟩ := two
    exact Or.inl ⟨a, b, sub0 a ca, sub0 b cb, ne⟩
  have key : ∀ n, ∀ A S, SteenReg g.C.edge g.r (fun w => SccIn g.C.edge v w) A S →
      countP S g.verts = n → (∀ w, g.Cmp j v w → S w) →
      ∃ A' S', g.Reg A' S' ∧ ∀ w, S' w ↔ g.Cmp j v w := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro A S hreg hcnt hsub
      have hinv := steen_inv hT hreg
      by_cases hent : ∃ e, Entries (cutE g.C.edge A) g.r S e ∧ g.Cmp j v e
      · obtain ⟨e, he, ce⟩ := hent
        refine ⟨A, S, ⟨_, hT, hreg⟩, fun w => ⟨fun sw => ?_, hsub w⟩⟩
        have n0S := hsub n0 n0c
        have le1 : g.lv e ≤ j := n0l ▸ hinv.entry_le he n0S
        have le2 : j ≤ g.lv e := ce.2.1
        have hl : ∀ x, S x → j ≤ g.lv x := fun x hx => by
          have := hinv.entry_le he hx
          omega
        have p1 := hinv.path he.1 sw
        have p2 := hinv.path sw he.1
        have cew : g.Cmp j e w := ⟨le2, hl w sw,
          reach_mono (fun a b t => ⟨hl a t.1, hl b t.2.1, t.2.2⟩) p1,
          reach_mono (fun a b t => ⟨hl a t.1, hl b t.2.1, t.2.2⟩) p2⟩
        exact sccJ_trans ce cew
      · have vS : S v := hsub v cvv
        have hnc : ∀ w, g.Cmp j v w → ¬ (A w ∨ Entries (cutE g.C.edge A) g.r S w) := by
          rintro w cw (aw | ew)
          · exact hinv.disj w (hsub w cw) aw
          · exact hent ⟨w, ew, cw⟩
        have inC : ∀ x y, inside g.C.edge (g.Cmp j v) x y →
            cutE g.C.edge (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x) x y :=
          fun x y t => ⟨t.2.2, hnc y t.2.1⟩
        have hCC : ∀ w, g.Cmp j v w → SccIn
            (cutE g.C.edge (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x)) v w :=
          fun w cw => ⟨reach_mono inC (cmp_path cvv cw), reach_mono inC (cmp_path cw cvv)⟩
        have nt : Nontriv
            (cutE g.C.edge (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x))
            (fun w => SccIn (cutE g.C.edge
              (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x)) v w) := by
          obtain ⟨a, b, ca, cb, ne⟩ := two
          exact Or.inl ⟨a, b, hCC a ca, hCC b cb, ne⟩
        have hreg' := SteenReg.child (fun w => SccIn (cutE g.C.edge
          (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x)) v w) hreg vS (fun w => Iff.rfl) nt
        have h' := hinv.child vS (fun _ => Iff.rfl) (fun w => Iff.rfl) nt
        have sub' := hinv.child_sub vS (fun _ => Iff.rfl) (fun w => Iff.rfl)
        obtain ⟨x, hx⟩ := hinv.exists_entry
        have xv : x ∈ g.verts := hinv.vs x hx.1
        have xn : ¬ SccIn (cutE g.C.edge
            (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x)) v x :=
          fun sx => h'.disj x sx (Or.inr hx)
        have lt : countP (fun w => SccIn (cutE g.C.edge
            (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x)) v w) g.verts < countP S g.verts :=
          countP_lt (fun y hy => sub' y hy) xn hx.1 g.verts xv
        exact ih _ (by omega) _ _ hreg' rfl hCC
  exact key _ _ _ (SteenReg.top) rfl (fun w cw => sub0 w cw)

/-! ### S2: single-entry level regions -/

theorem RegInv.single_entry (h : g.RegInv A S) {hh : Nat} (hhS : S hh)
    (only : ∀ e, Entries (cutE g.C.edge A) g.r S e → e = hh)
    (lvl : ∀ w, S w ↔ g.Cmp (g.lv hh) hh w) :
    ∀ u ∈ g.verts, S u ↔ (u = hh ∨ NL g.C.edge g.r hh u) := by
  have hm : hh ∈ g.verts := h.vs hh hhS
  have domS : ∀ w, S w → g.Dm hh w := by
    intro w sw av
    have key : ∀ y, AvoidFrom g.r g.C.edge hh y → S y → False := by
      intro y ay
      induction ay with
      | root hne =>
        intro sy
        exact hne (only _ (h.entry_iff.2 ⟨sy, Or.inl rfl⟩)).symm
      | @step x y' ax ey ne ih =>
        intro sy'
        by_cases sx : S x
        · exact ih sx
        · exact ne (only y' (h.entry_iff.2 ⟨sy', Or.inr ⟨x, sx, ey⟩⟩))
    exact key w av sw
  have uniq : ∀ w, SccJ g.C.edge g.r g.verts (lev g.C.edge g.r g.verts hh) hh w →
      lev g.C.edge g.r g.verts w = lev g.C.edge g.r g.verts hh → w = hh := by
    intro w cw eq
    refine Classical.byContradiction fun ne => ?_
    have sw : S w := (lvl w).2 cw
    have lt := lev_lt g.C g.r g.verts (g.anc hh hm) (g.anc w (h.vs w sw)) (fun e => ne e.symm)
      (domS w sw) hm
    omega
  have top := sccJ_top g.C g.r g.verts g.nodup g.anc g.mem (n := hh) (v := hh) hm
    (sccJ_refl (Nat.le_refl _)) uniq
  intro u hu
  exact (lvl u).trans (top u hu)

end SglCtx

end LNF.Irreducible
