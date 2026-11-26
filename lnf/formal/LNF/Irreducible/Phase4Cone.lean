module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase4Ins
import LNF.Irreducible.Phase3A
import LNF.Irreducible.DelCov

public section

/-! Cone completeness of the deletion-side Phase-4 sweep (`irred:thm:r5` (iii)).

The deletion variant of Phase 4 (`alg:reparent`) runs a worklist search seeded with the deletion
source `x` and the re-hung vertices inside `T'(top)`; from a visited vertex `v` it pushes the sources
of `v`'s non-back predecessor pairs -- the plain predecessors of `v` and the sources of `v`'s records
-- unless they are ancestors-or-self of `top`.  This module proves:

* `cone_complete` (post-state graph theory): in a DFS configuration, a vertex `v` of `T(c0)` with
  no proper ancestor `b ∈ T(c0)` holding `v` in its local body, which reaches a seed by a walk
  through `T(c0) \ {c0}`, lies in the lifted backward cone (`Cone`) of the seeds: the closure
  under plain non-back predecessors and record sources, through non-ancestors of `top`.
* `coneSweep_covers` / `coneSweep_done`: the worklist search terminates within an explicit fuel
  bound and visits every vertex of the cone, given neighbour lists containing the plain non-back
  predecessors and the record sources.
* `del_stale_cone`: on a tree-edge deletion (D3, D6), a stale vertex -- unclaimed by the Phase-3
  rebuild, whose entry is a corrected stage `c0` -- lies in that cone: its pre-state membership
  witness dies at `x` or at a re-hung vertex (the witness dichotomy), and it is held by no surviving
  stage of `T'(c0)`.  If `c0` is an ancestor of `top`, the dead witness used the deleted edge, so
  `y` and with it every ancestor of `top` below `c0` stays in `c0`'s post-state body.
* `del_sweep_visits` / `del_phase4`: hence the sweep visits every such stale vertex, which
  discharges the visit hypothesis of `reg_phase4` for the deletion side.

The neighbour lists are an abstract hypothesis: they must contain the post-state record sources at
visit time (the maintained `loopEntries` read by the sweep), and the binding of the maintained
records to the post-state records is the records side of the repair (`thm:o2o3`/`thm:o5o6`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### Edge classes and the left-closed regions of a DFS jungle -/

section
variable (G : NConf Nat)

/-- Every edge is a tree/forward edge, a back edge, or a cross edge to the left. -/
theorem edge_class {a b : Nat} (e : G.edge a b) :
    G.jungle.Anc a b ∨ G.jungle.Anc b a ∨ G.jungle.post (some b) < G.jungle.pre (some a) := by
  rcases G.dfs_valid (some a) (some b) (Or.inl ⟨a, b, rfl, rfl, e⟩) with h | h | h
  · exact Or.inl (real_tree_project' h)
  · exact Or.inr (Or.inl (real_tree_project' h))
  · exact Or.inr (Or.inr h)

/-- A non-back edge leaving `T(b)` lands to the left of `b`. -/
theorem nonback_in {a a' b : Nat} (e : G.edge a a') (nb : ¬ G.jungle.Anc a' a)
    (ba : G.jungle.Anc b a) :
    G.jungle.Anc b a' ∨ G.jungle.post (some a') < G.jungle.pre (some b) := by
  rcases edge_class G e with h | h | h
  · exact Or.inl (ancestor_trans' ba h)
  · exact absurd h nb
  · by_cases ba' : G.jungle.Anc b a'
    · exact Or.inl ba'
    · right
      have i1 := (ancestor_iff_interval' G.jungle b a).mp ba
      have i2 : ¬ (G.jungle.pre (some b) ≤ G.jungle.pre (some a') ∧
          G.jungle.post (some a') ≤ G.jungle.post (some b)) :=
        fun h' => ba' ((ancestor_iff_interval' G.jungle b a').mpr h')
      have va := G.jungle.interval_valid (some a)
      have va' := G.jungle.interval_valid (some a')
      rcases G.jungle.interval_laminar (some b) (some a') with c | c | c | c
      · exact absurd c i2
      · omega
      · omega
      · exact c

/-- The region left of `b` is closed under non-back edges. -/
theorem nonback_left {a a' b : Nat} (e : G.edge a a') (nb : ¬ G.jungle.Anc a' a)
    (l : G.jungle.post (some a) < G.jungle.pre (some b)) :
    G.jungle.post (some a') < G.jungle.pre (some b) := by
  have va := G.jungle.interval_valid (some a)
  rcases edge_class G e with h | h | h
  · have := (ancestor_iff_interval' G.jungle a a').mp h
    omega
  · exact absurd h nb
  · omega

/-- A non-back path from `T(b) ∪ left(b)` stays in `T(b) ∪ left(b)`. -/
theorem nonback_region {S : Nat → Nat → Prop}
    (hS : ∀ a a', S a a' → G.edge a a' ∧ ¬ G.jungle.Anc a' a) {b w1 w2 : Nat}
    (p : Reach S w1 w2)
    (h1 : G.jungle.Anc b w1 ∨ G.jungle.post (some w1) < G.jungle.pre (some b)) :
    G.jungle.Anc b w2 ∨ G.jungle.post (some w2) < G.jungle.pre (some b) := by
  induction p with
  | refl => exact h1
  | @tail c d _ st ih =>
    rcases ih with h | h
    · exact nonback_in G (hS c d st).1 (hS c d st).2 h
    · exact Or.inr (nonback_left G (hS c d st).1 (hS c d st).2 h)

/-- A non-back path between two vertices of `T(b)` stays inside `T(b)`. -/
theorem nonback_stay {S : Nat → Nat → Prop}
    (hS : ∀ a a', S a a' → G.edge a a' ∧ ¬ G.jungle.Anc a' a) {b w1 w2 : Nat}
    (p : Reach S w1 w2) (h1 : G.jungle.Anc b w1) (h2 : G.jungle.Anc b w2) :
    Reach (inside G.edge (G.jungle.Anc b)) w1 w2 := by
  have aux : ∀ w, Reach S w1 w →
      (G.jungle.Anc b w ∧ Reach (inside G.edge (G.jungle.Anc b)) w1 w) ∨
        G.jungle.post (some w) < G.jungle.pre (some b) := by
    intro w q
    induction q with
    | refl => exact Or.inl ⟨h1, Reach.refl⟩
    | @tail c d _ st ih =>
      rcases ih with ⟨bc, r⟩ | h
      · rcases nonback_in G (hS c d st).1 (hS c d st).2 bc with bd | h
        · exact Or.inl ⟨bd, Reach.tail r ⟨bc, bd, (hS c d st).1⟩⟩
        · exact Or.inr h
      · exact Or.inr (nonback_left G (hS c d st).1 (hS c d st).2 h)
  rcases aux w2 p with ⟨_, r⟩ | h
  · exact r
  · exfalso
    have i := (ancestor_iff_interval' G.jungle b w2).mp h2
    have v := G.jungle.interval_valid (some w2)
    omega

end

/-- The last edge of a walk entering a set from outside. -/
theorem entry_split {V : Type} {S : V → V → Prop} {P : V → Prop} {w z : V} (p : Reach S w z)
    (nw : ¬ P w) (pz : P z) :
    ∃ f e, Reach S w f ∧ ¬ P f ∧ S f e ∧ P e ∧ Reach S e z := by
  induction p with
  | refl => exact absurd pz nw
  | @tail c d pc st ih =>
    by_cases hc : P c
    · obtain ⟨f, e, wf, nf, sfe, pe, ec⟩ := ih hc
      exact ⟨f, e, wf, nf, sfe, pe, Reach.tail ec st⟩
    · exact ⟨c, d, pc, hc, st, pz, Reach.refl⟩

/-- A minimizer of a natural-number measure over a nonempty predicate. -/
theorem exists_min_measure {α : Type} (f : α → Nat) {P : α → Prop} {a : α} (ha : P a) :
    ∃ m, P m ∧ ∀ b, P b → f m ≤ f b := by
  refine Classical.byContradiction fun hne => ?_
  have key : ∀ n, ∀ a, f a = n → ¬ P a := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro a hfa hPa
      apply hne
      refine ⟨a, hPa, fun b hb => Classical.byContradiction fun nle => ?_⟩
      exact ih (f b) (by omega) b rfl hb
  exact key _ a rfl ha

/-! ### The lifted backward cone -/

/-- The lifted backward cone of the Phase-4 deletion sweep in the post state `G`: the seeds, closed
under plain non-back predecessors and record sources that pass the push guard `ok`. -/
inductive ConeG (G : NConf Nat) (ok : Nat → Prop) (Seed : Nat → Prop) : Nat → Prop
  | seed {v : Nat} : Seed v → ConeG G ok Seed v
  | raw {a b : Nat} : ConeG G ok Seed b → G.edge a b → ¬ G.jungle.Anc b a → ok a → ConeG G ok Seed a
  | record {b f e : Nat} : ConeG G ok Seed b → Records G.edge (G.jungle.Anc b) b f e → ok f →
      ConeG G ok Seed f

/-- The cone with the push guard of the tree-edge deletion sweep: not an ancestor-or-self of
`top`. -/
abbrev Cone (G : NConf Nat) (top : Option Nat) (Seed : Nat → Prop) : Nat → Prop :=
  ConeG G (fun w => ¬ AncO G.jungle (some w) top) Seed

/-- **Cone completeness (post-state form).**  Let every proper descendant of `c0` that is an
ancestor-or-self of `top` lie in `c0`'s local body (vacuous when `c0 ∈ T(top)`).  A proper descendant
`v` of `c0` that lies in the local body of no ancestor `b ∈ T(c0)` other than itself, and that
reaches a seed `s` (in `T(c0)`, or not an ancestor of `c0`) by a walk whose non-final vertices lie
in `T(c0) \ {c0}`, is in the cone.

The proof is by strong induction on `pre(v)`.  Along the walk, the vertices reached from `v` by
non-back steps inside `T(c0)` stay in `T(v) ∪ left(v)` and outside `c0`'s body (as `v` is), hence
are not ancestors-or-self of `top`.  At a back edge `a → b` leaving that set,
either `v` would lie in `b`'s local body (excluded), or `b` lies left of `v`; then the outermost
`b* ∈ T(c0)` holding `b` in its body satisfies the same hypotheses with `pre(b*) < pre(v)`, so it is
in the cone, and the non-back path from `v` enters `T(b*)` by a record `(f, e)` of `b*`. -/
theorem cone_complete_g (G : NConf Nat) (ok : Nat → Prop) (Seed : Nat → Prop) (c0 : Nat)
    (hok : ∀ w, G.jungle.Anc c0 w → w ≠ c0 → ¬ LocalBody G.edge (G.jungle.Anc c0) c0 w → ok w)
    {s : Nat}
    (hs : Seed s) (hsc : G.jungle.Anc c0 s ∨ ¬ G.jungle.Anc s c0) {v : Nat}
    (hv : G.jungle.Anc c0 v) (hv0 : v ≠ c0)
    (star : ∀ b, G.jungle.Anc c0 b → G.jungle.Anc b v → b ≠ v →
      ¬ LocalBody G.edge (G.jungle.Anc b) b v)
    (walk : Reach (fun a b => G.edge a b ∧ G.jungle.Anc c0 a ∧ a ≠ c0) v s) :
    ConeG G ok Seed v := by
  let W : Nat → Nat → Prop := fun a b => G.edge a b ∧ G.jungle.Anc c0 a ∧ a ≠ c0
  let Dst : Nat → Nat → Prop := fun a b =>
    G.edge a b ∧ ¬ G.jungle.Anc b a ∧ G.jungle.Anc c0 a ∧ G.jungle.Anc c0 b
  have hD : ∀ a b, Dst a b → G.edge a b ∧ ¬ G.jungle.Anc b a := fun a b h => ⟨h.1, h.2.1⟩
  -- a non-back step inside `T(c0)` never enters `c0`
  have tgt : ∀ {w z}, Reach Dst w z → w ≠ c0 → z ≠ c0 := by
    intro w z p hw
    cases p with
    | refl => exact hw
    | tail _ st => exact fun h => st.2.1 (by rw [h]; exact st.2.2.1)
  have toW : ∀ {w z}, Reach Dst w z → w ≠ c0 → Reach W w z := by
    intro w z p hw
    induction p with
    | refl => exact Reach.refl
    | @tail c d pc st ih => exact Reach.tail ih ⟨st.1, st.2.2.1, tgt pc hw⟩
  -- tree paths inside `T(c0)` are non-back paths
  have tree : ∀ {a b}, G.jungle.Anc c0 a → G.jungle.Anc a b → Reach Dst a b := by
    intro a b c0a ab
    induction ab with
    | refl => exact Reach.refl
    | @tail p q ap pq ih =>
      have pq' : G.jungle.parent q = some p := pq
      refine Reach.tail ih ⟨G.real_tree_edges p q pq, fun qp => ?_, ancestor_trans' c0a ap,
        ancestor_trans' c0a (Reach.tail ap pq)⟩
      have s1 := G.jungle.parent_strict q
      rw [pq'] at s1
      have := (ancestor_iff_interval' G.jungle q p).mp qp
      omega
  suffices main : ∀ n v, G.jungle.pre (some v) = n → G.jungle.Anc c0 v → v ≠ c0 →
      (∀ b, G.jungle.Anc c0 b → G.jungle.Anc b v → b ≠ v →
        ¬ LocalBody G.edge (G.jungle.Anc b) b v) →
      Reach W v s → ConeG G ok Seed v from main _ v rfl hv hv0 star walk
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro v hn hv hv0 star walk
  -- vertices reached from `v` by non-back steps are outside `c0`'s body, hence pass the guard
  have inT : ∀ {w}, Reach Dst v w → G.jungle.Anc c0 w := by
    intro w p
    cases p with
    | refl => exact hv
    | tail _ st => exact st.2.2.2
  have notTop : ∀ {w}, Reach Dst v w → ok w := by
    intro w p
    refine hok w (inT p) (tgt p hv0) fun lb => ?_
    exact star c0 (ancestor_refl' G.jungle c0) hv (fun h => hv0 h.symm)
      ⟨hv, reach_trans (reach_mono (fun a b h => ⟨h.2.2.1, h.2.2.2, h.1⟩) p) lb.2⟩
  have back : ∀ {z}, Reach Dst v z → ConeG G ok Seed z → ConeG G ok Seed v := by
    intro z p
    induction p with
    | refl => exact id
    | @tail c d pc st ih => exact fun cd => ih (ConeG.raw cd st.1 st.2.1 (notTop pc))
  -- the back-edge case
  have bcase : ∀ a b, Reach Dst v a → G.edge a b → G.jungle.Anc b a → G.jungle.Anc c0 b →
      Reach W b s → ¬ Reach Dst v b → ConeG G ok Seed v := by
    intro a b da e ba c0b wb ndb
    rcases nonback_region G hD da (Or.inl (ancestor_refl' G.jungle v)) with va | la
    · rcases anc_comparable G.jungle ba va with bv | vb
      · by_cases bev : b = v
        · rw [bev] at ndb
          exact absurd Reach.refl ndb
        · exact absurd ⟨bv, Reach.tail (nonback_stay G hD da bv (ancestor_trans' bv va))
            ⟨ancestor_trans' bv va, ancestor_refl' G.jungle b, e⟩⟩ (star b c0b bv bev)
      · exact absurd (tree hv vb) ndb
    · -- `a` lies left of `v`
      have va' := G.jungle.interval_valid (some a)
      have iba := (ancestor_iff_interval' G.jungle b a).mp ba
      have Pb : G.jungle.Anc c0 b ∧ G.jungle.Anc b b ∧
          LocalBody G.edge (G.jungle.Anc b) b b :=
        ⟨c0b, ancestor_refl' G.jungle b, ancestor_refl' G.jungle b, Reach.refl⟩
      obtain ⟨bs, ⟨c0bs, bsb, lbs⟩, minb⟩ := exists_min_measure (fun z => G.jungle.pre (some z))
        (P := fun z => G.jungle.Anc c0 z ∧ G.jungle.Anc z b ∧
          LocalBody G.edge (G.jungle.Anc z) z b) Pb
      have lebs := minb b Pb
      have bsa := ancestor_trans' bsb ba
      have ltv : G.jungle.pre (some bs) < G.jungle.pre (some v) := by
        omega
      -- `v` is outside `T(b*)`
      have nvbs : ¬ G.jungle.Anc bs v := by
        intro bsv
        have ne : bs ≠ v := fun h => by rw [h] at ltv; omega
        exact star bs c0bs bsv ne ⟨bsv, reach_trans
          (Reach.tail (nonback_stay G hD da bsv bsa) ⟨bsa, bsb, e⟩) lbs.2⟩
      have bsne : bs ≠ c0 := fun h => nvbs (by rw [h]; exact hv)
      -- no proper ancestor of `b*` in `T(c0)` holds `b*`
      have starbs : ∀ z, G.jungle.Anc c0 z → G.jungle.Anc z bs → z ≠ bs →
          ¬ LocalBody G.edge (G.jungle.Anc z) z bs := by
        intro z c0z zbs zne lbz
        have zb := ancestor_trans' zbs bsb
        have r : Reach (inside G.edge (G.jungle.Anc z)) b bs :=
          reach_mono (fun p q h => ⟨ancestor_trans' zbs h.1, ancestor_trans' zbs h.2.1, h.2.2⟩)
            lbs.2
        have m := minb z ⟨c0z, zb, zb, reach_trans r lbz.2⟩
        have := proper_ancestor_pre_lt' zbs zne
        omega
      have walkbs : Reach W bs s := reach_trans (toW (tree c0bs bsb) bsne) wb
      have conebs := ih _ (by rw [← hn]; exact ltv) bs rfl c0bs bsne starbs walkbs
      -- the last entry of the non-back path into `T(b*)` is a record of `b*`
      obtain ⟨f, e', df, nf, st, ein, ea⟩ :=
        entry_split (P := fun z => G.jungle.Anc bs z) da nvbs bsa
      have ebs : e' ≠ bs := by
        intro h
        apply ndb
        have : Reach Dst v bs := by rw [← h]; exact Reach.tail df st
        exact reach_trans this (tree c0bs bsb)
      have recd : Records G.edge (G.jungle.Anc bs) bs f e' :=
        ⟨⟨ein, reach_trans (Reach.tail (nonback_stay G hD ea ein bsa) ⟨bsa, bsb, e⟩) lbs.2⟩,
          ebs, st.1, nf⟩
      exact back df (ConeG.record conebs recd (notTop df))
  -- follow the walk: each prefix ends at a non-back descendant of `v`, or `v` is in the cone
  have claim : ∀ c, Reach W v c → Reach W c s → G.jungle.Anc c0 c →
      Reach Dst v c ∨ ConeG G ok Seed v := by
    intro c p
    induction p with
    | refl => exact fun _ _ => Or.inl Reach.refl
    | @tail b c' _ st ih =>
      intro wc c0c
      rcases ih (reach_trans (reach_edge st) wc) st.2.1 with db | done
      · by_cases bk : G.jungle.Anc c' b
        · by_cases dc : Reach Dst v c'
          · exact Or.inl dc
          · exact Or.inr (bcase b c' db st.1 bk c0c wc dc)
        · exact Or.inl (Reach.tail db ⟨st.1, bk, st.2.1, c0c⟩)
      · exact Or.inr done
  cases walk with
  | refl => exact ConeG.seed hs
  | @tail a _ wa st =>
    rcases claim a wa (reach_edge st) st.2.1 with da | done
    · by_cases sa : G.jungle.Anc s a
      · have c0s : G.jungle.Anc c0 s := by
          rcases hsc with h | h
          · exact h
          · rcases anc_comparable G.jungle sa st.2.1 with h' | h'
            · exact absurd h' h
            · exact h'
        by_cases ds : Reach Dst v s
        · exact back ds (ConeG.seed hs)
        · exact bcase a s da st.1 sa c0s Reach.refl ds
      · exact back da (ConeG.raw (ConeG.seed hs) st.1 sa (notTop da))
    · exact done

/-- `cone_complete_g` with the tree-edge deletion guard: every proper descendant of `c0` that is an
ancestor-or-self of `top` lies in `c0`'s local body. -/
theorem cone_complete (G : NConf Nat) (top : Option Nat) (Seed : Nat → Prop) (c0 : Nat)
    (hc0 : ∀ w, G.jungle.Anc c0 w → w ≠ c0 → AncO G.jungle (some w) top →
      LocalBody G.edge (G.jungle.Anc c0) c0 w) {s : Nat}
    (hs : Seed s) (hsc : G.jungle.Anc c0 s ∨ ¬ G.jungle.Anc s c0) {v : Nat}
    (hv : G.jungle.Anc c0 v) (hv0 : v ≠ c0)
    (star : ∀ b, G.jungle.Anc c0 b → G.jungle.Anc b v → b ≠ v →
      ¬ LocalBody G.edge (G.jungle.Anc b) b v)
    (walk : Reach (fun a b => G.edge a b ∧ G.jungle.Anc c0 a ∧ a ≠ c0) v s) :
    Cone G top Seed v :=
  cone_complete_g G _ Seed c0 (fun w a ne nlb t => nlb (hc0 w a ne t)) hs hsc hv hv0 star walk

/-! ### The worklist sweep -/

open Classical in
/-- One step of the Phase-4 deletion sweep: pop `v`; if unseen, mark it seen and push every
neighbour that passes the guard `ok` and is not yet seen.  (The staleness lift performed at a visit
does not change which vertices are visited.) -/
@[expose] noncomputable def coneStep (nb : Nat → List Nat) (ok : Nat → Prop) :
    List Nat × List Nat → List Nat × List Nat
  | ([], seen) => ([], seen)
  | (v :: wl, seen) =>
    if v ∈ seen then (wl, seen)
    else (wl ++ (nb v).filter (fun w => decide (ok w ∧ w ∉ v :: seen)), v :: seen)

/-- The sweep with `fuel` steps on the state `(worklist, seen)`. -/
@[expose] noncomputable def coneSweep (nb : Nat → List Nat) (ok : Nat → Prop) :
    Nat → List Nat × List Nat → List Nat × List Nat
  | 0, st => st
  | fuel + 1, st => coneSweep nb ok fuel (coneStep nb ok st)

section
variable (nb : Nat → List Nat) (ok : Nat → Prop)

/-- The sweep invariant: every seen vertex has its admissible neighbours seen or pending, and every
seed is seen or pending. -/
def SweepInv (S : Nat → Prop) (st : List Nat × List Nat) : Prop :=
  (∀ v ∈ st.2, ∀ w ∈ nb v, ok w → w ∈ st.2 ∨ w ∈ st.1) ∧ (∀ s, S s → s ∈ st.2 ∨ s ∈ st.1)

theorem coneStep_inv (S : Nat → Prop) (st : List Nat × List Nat) (h : SweepInv nb ok S st) :
    SweepInv nb ok S (coneStep nb ok st) := by
  classical
  obtain ⟨wl, seen⟩ := st
  obtain ⟨h1, h2⟩ := h
  cases wl with
  | nil => exact ⟨h1, h2⟩
  | cons v wl =>
    by_cases hv : v ∈ seen
    · have eq : coneStep nb ok (v :: wl, seen) = (wl, seen) := by
        simp only [coneStep, hv, ↓reduceIte]
      rw [eq]
      have red : ∀ w, w ∈ seen ∨ w ∈ v :: wl → w ∈ seen ∨ w ∈ wl := by
        intro w hw
        rcases hw with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inl (h ▸ hv)
          · exact Or.inr h
      exact ⟨fun v' hv' w hw okw => red w (h1 v' hv' w hw okw), fun s hs => red s (h2 s hs)⟩
    · have eq : coneStep nb ok (v :: wl, seen) =
          (wl ++ (nb v).filter (fun w => decide (ok w ∧ w ∉ v :: seen)), v :: seen) := by
        simp only [coneStep, hv, ↓reduceIte]
      rw [eq]
      have red : ∀ w, w ∈ seen ∨ w ∈ v :: wl → w ∈ v :: seen ∨
          w ∈ wl ++ (nb v).filter (fun w => decide (ok w ∧ w ∉ v :: seen)) := by
        intro w hw
        rcases hw with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inr h))
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inl (List.mem_cons.mpr (Or.inl h))
          · exact Or.inr (List.mem_append.mpr (Or.inl h))
      refine ⟨fun v' hv' w hw okw => ?_, fun s hs => red s (h2 s hs)⟩
      rcases List.mem_cons.mp hv' with e | hv'
      · by_cases hs : w ∈ v :: seen
        · exact Or.inl hs
        · refine Or.inr (List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨?_, ?_⟩)))
          · rw [e] at hw; exact hw
          · exact decide_eq_true ⟨okw, hs⟩
      · exact red w (h1 v' hv' w hw okw)

theorem coneSweep_inv (S : Nat → Prop) :
    ∀ fuel st, SweepInv nb ok S st → SweepInv nb ok S (coneSweep nb ok fuel st) := by
  intro fuel
  induction fuel with
  | zero => exact fun _ h => h
  | succ fuel ih => exact fun st h => ih _ (coneStep_inv nb ok S st h)

theorem coneSweep_nil : ∀ fuel seen, coneSweep nb ok fuel ([], seen) = ([], seen) := by
  intro fuel
  induction fuel with
  | zero => exact fun _ => rfl
  | succ fuel ih => exact fun seen => ih seen

/-- Marking a vertex of `U` seen drops the count of unseen `U`-vertices. -/
theorem countP_unseen_step (seen : List Nat) {v : Nat} (hn : v ∉ seen) :
    ∀ U : List Nat, v ∈ U →
      U.countP (fun w => decide (w ∉ v :: seen)) + 1 ≤ U.countP (fun w => decide (w ∉ seen)) := by
  intro U
  induction U with
  | nil => intro hv; cases hv
  | cons a U ih =>
    intro hv
    have mono : U.countP (fun w => decide (w ∉ v :: seen)) ≤
        U.countP (fun w => decide (w ∉ seen)) :=
      List.countP_mono_left (fun x _ hx => by
        simp only [decide_eq_true_eq] at hx ⊢
        exact fun h => hx (List.mem_cons.mpr (Or.inr h)))
    by_cases hav : a = v
    · rw [hav, List.countP_cons_of_neg (by simp), List.countP_cons_of_pos (by simpa using hn)]
      omega
    · have hvU : v ∈ U := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h.symm hav
        · exact h
      have := ih hvU
      by_cases has : a ∈ seen
      · rw [List.countP_cons_of_neg (by simp [has]), List.countP_cons_of_neg (by simp [has])]
        exact this
      · rw [List.countP_cons_of_pos (by simp [has, hav]),
          List.countP_cons_of_pos (by simpa using has)]
        omega

/-- **Termination.**  With every pushed vertex in the finite list `U` and at most `B` neighbours per
vertex, the sweep empties its worklist within `|U|·(B+1) + |worklist|` steps. -/
theorem coneSweep_done (U : List Nat) (B : Nat) (hU : ∀ v w, w ∈ nb v → w ∈ U)
    (hB : ∀ v, (nb v).length ≤ B) :
    ∀ fuel (st : List Nat × List Nat), (∀ w ∈ st.1, w ∈ U) →
      U.countP (fun w => decide (w ∉ st.2)) * (B + 1) + st.1.length ≤ fuel →
      (coneSweep nb ok fuel st).1 = [] := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro st _ h
    have : st.1.length = 0 := by omega
    exact List.length_eq_zero_iff.mp this
  | succ fuel ih =>
    intro st hst hμ
    obtain ⟨wl, seen⟩ := st
    cases wl with
    | nil =>
      show (coneSweep nb ok fuel (coneStep nb ok ([], seen))).1 = []
      have : coneStep nb ok ([], seen) = ([], seen) := rfl
      rw [this, coneSweep_nil]
    | cons v wl =>
      show (coneSweep nb ok fuel (coneStep nb ok (v :: wl, seen))).1 = []
      have vU : v ∈ U := hst v (List.mem_cons.mpr (Or.inl rfl))
      have wlU : ∀ w ∈ wl, w ∈ U := fun w hw => hst w (List.mem_cons.mpr (Or.inr hw))
      simp only [List.length_cons] at hμ
      by_cases hv : v ∈ seen
      · have eq : coneStep nb ok (v :: wl, seen) = (wl, seen) := by
          simp only [coneStep, hv, ↓reduceIte]
        rw [eq]
        exact ih _ wlU (by simp only at hμ ⊢; omega)
      · have eq : coneStep nb ok (v :: wl, seen) =
            (wl ++ (nb v).filter (fun w => decide (ok w ∧ w ∉ v :: seen)), v :: seen) := by
          simp only [coneStep, hv, ↓reduceIte]
        rw [eq]
        apply ih
        · intro w hw
          rcases List.mem_append.mp hw with h | h
          · exact wlU w h
          · exact hU v w (List.mem_filter.mp h).1
        · have c1 := countP_unseen_step seen hv U vU
          have fl : ((nb v).filter (fun w => decide (ok w ∧ w ∉ v :: seen))).length ≤ B :=
            Nat.le_trans (List.length_filter_le _ _) (hB v)
          have m1 : U.countP (fun w => decide (w ∉ v :: seen)) * (B + 1) + (B + 1) ≤
              U.countP (fun w => decide (w ∉ seen)) * (B + 1) := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ c1
          simp only [List.length_append]
          omega

/-- **Coverage.**  If the sweep, started from a worklist containing every seed, empties its
worklist, it has visited every vertex of the cone, provided each vertex's neighbour list contains
its plain non-back predecessors and its record sources. -/
theorem coneSweep_covers_g (G : NConf Nat) (ok : Nat → Prop) (Seed : Nat → Prop)
    (nb : Nat → List Nat)
    (hraw : ∀ a b, G.edge a b → ¬ G.jungle.Anc b a → a ∈ nb b)
    (hrec : ∀ b f e, Records G.edge (G.jungle.Anc b) b f e → f ∈ nb b)
    (wl0 : List Nat) (hseed : ∀ s, Seed s → s ∈ wl0) (fuel : Nat)
    (hfin : (coneSweep nb ok fuel (wl0, [])).1 = []) :
    ∀ v, ConeG G ok Seed v →
      v ∈ (coneSweep nb ok fuel (wl0, [])).2 := by
  have init : SweepInv nb ok Seed (wl0, []) :=
    ⟨fun v hv => absurd hv List.not_mem_nil, fun s hs => Or.inr (hseed s hs)⟩
  have inv := coneSweep_inv nb ok Seed fuel (wl0, []) init
  unfold SweepInv at inv
  rw [hfin] at inv
  obtain ⟨cl, sd⟩ := inv
  intro v cv
  induction cv with
  | seed hs =>
    rcases sd _ hs with h | h
    · exact h
    · cases h
  | raw _ e nb' na ih =>
    rcases cl _ ih _ (hraw _ _ e nb') na with h | h
    · exact h
    · cases h
  | record _ r nf ih =>
    rcases cl _ ih _ (hrec _ _ _ r) nf with h | h
    · exact h
    · cases h


/-- `coneSweep_covers_g` with the tree-edge deletion guard. -/
theorem coneSweep_covers (G : NConf Nat) (top : Option Nat) (Seed : Nat → Prop)
    (nb : Nat → List Nat)
    (hraw : ∀ a b, G.edge a b → ¬ G.jungle.Anc b a → a ∈ nb b)
    (hrec : ∀ b f e, Records G.edge (G.jungle.Anc b) b f e → f ∈ nb b)
    (wl0 : List Nat) (hseed : ∀ s, Seed s → s ∈ wl0) (fuel : Nat)
    (hfin : (coneSweep nb (fun w => ¬ AncO G.jungle (some w) top) fuel (wl0, [])).1 = []) :
    ∀ v, Cone G top Seed v →
      v ∈ (coneSweep nb (fun w => ¬ AncO G.jungle (some w) top) fuel (wl0, [])).2 :=
  coneSweep_covers_g G _ Seed nb hraw hrec wl0 hseed fuel hfin
end

/-! ### Stale vertices of a tree-edge deletion lie in the cone -/

/-- Seeds of the deletion sweep: the deletion source `x` and the re-hung vertices (pre-state
`T(y)`) inside `T'(top)`. -/
@[expose] def DelSeed (C C' : NConf Nat) (x y : Nat) (top : Option Nat) (v : Nat) : Prop :=
  v = x ∨ (C.jungle.Anc y v ∧ AncO C'.jungle top (some v))

section
variable {C C' : NConf Nat} {x y : Nat}

/-- Under D6 every re-hung vertex lies in `T'(top)`: `y` itself changes its parent (the deleted
tree edge is gone), and a re-hung vertex whose parent is unchanged hangs below a re-hung one. -/
theorem DelUpdate.movers_top (U : DelUpdate C C' x y) {top : Option Nat}
    (d6 : ∀ u, C'.jungle.parent u ≠ C.jungle.parent u → AncO C'.jungle top (some u))
    {m : Nat} (ym : C.jungle.Anc y m) : AncO C'.jungle top (some m) := by
  induction ym with
  | refl => exact d6 y U.y_moved
  | @tail b m' _ pe ih =>
    by_cases ch : C'.jungle.parent m' = C.jungle.parent m'
    · have pe' : C'.jungle.parent m' = some b := by rw [ch]; exact pe
      exact ancO_trans ih (ancO_some.mpr (reach_edge pe'))
    · exact d6 m' ch

/-- A tree path stays inside any set containing the subtree of its start. -/
theorem tree_inside (G : NConf Nat) {P : Nat → Prop} {a b : Nat}
    (hP : ∀ z, G.jungle.Anc a z → P z) (ab : G.jungle.Anc a b) :
    Reach (inside G.edge P) a b := by
  induction ab with
  | refl => exact Reach.refl
  | @tail p q ap pq ih =>
    exact Reach.tail ih ⟨hP p ap, hP q (Reach.tail ap pq), G.real_tree_edges p q pq⟩

end

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}
variable (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
  (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
    SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
  (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)
  (hBk : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k → All k)

include D hsig hsig0 in
/-- **Stale vertices are in the cone (`thm:r5` (iii), witness dichotomy).**  On a tree-edge deletion
with D3 and D6 (`top` an ancestor of `y`), a vertex unclaimed by the Phase-3 rebuild whose entry is
a corrected stage `c0` (of any region `R`) lies in the lifted backward cone of `x` and the re-hung
vertices.  Its entry is its pre-state innermost stage `c0`; no surviving stage of `T'(c0)` holds it
(an unchanged one would be its pre-state stage, i.e. `c0`, a candidate); its pre-state membership
witness inside `T(c0)` therefore dies, at the deleted edge (reaching `x`) or at a re-hung vertex,
and `cone_complete` applies.  When `c0` is an ancestor of `top`, `T(c0)` keeps all its vertices, so
the witness died at the deleted edge and its suffix keeps `y` -- and every ancestor of `top` below
`c0` -- in `c0`'s post-state body. -/
theorem del_stale_cone (U : DelUpdate C C' x y) {top : Option Nat}
    (hy : AncO C'.jungle top (some y))
    (d6 : ∀ u, C'.jungle.parent u ≠ C.jungle.parent u → AncO C'.jungle top (some u))
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p) (R : Nat → Prop)
    {u c0 : Nat} (uv : u ∈ verts)
    (bf : bodyOf' C' verts O All u = false)
    (e : mixMap C C' verts Oc O All sig u = some c0)
    (cc : corrOf O (fun p => All p ∧ R p) c0 = true) :
    Cone C' top (DelSeed C C' x y top) u := by
  classical
  have cc' : c0 ∈ O ∧ All c0 ∧ R c0 := by unfold corrOf at cc; simpa using cc
  have au : ¬ All u := by
    intro au
    have corrU : corrOf O All u = true := by unfold corrOf; simp [(D.memO u).mpr uv, au]
    exact mix_hsigma D All sig hsig hsig0 (done := O) corrU bf e cc'.2.1
  have mb := mix_base (C := C) (Oc := Oc) (sig := sig) bf
  unfold baseMap at mb
  simp only [au, ↓reduceIte] at mb
  have e1 : (KK C verts Oc).hdr u = some c0 := by rw [← mb]; exact e
  by_cases um : C.jungle.Anc y u
  · exact ConeG.seed (Or.inr ⟨um, U.movers_top d6 um⟩)
  have uOc : u ∈ Oc := (D.memOc u).mpr uv
  obtain ⟨uc0, lbpre, innerPre⟩ :=
    (hdr_innermost C verts D.edgeIn' D.parentIn' D.memOc D.sortc uOc).2 c0 e1
  have c0nm : ¬ C.jungle.Anc y c0 := fun h => um (ancestor_trans' h lbpre.1)
  have c0u : C'.jungle.Anc c0 u := (U.anc_nonorphan um).mpr lbpre.1
  -- no surviving stage of `T'(c0)` holds `u`
  have star : ∀ b, C'.jungle.Anc c0 b → C'.jungle.Anc b u → b ≠ u →
      ¬ LocalBody C'.edge (C'.jungle.Anc b) b u := by
    intro b c0b bu bne lb
    have bv : b ∈ verts := anc_mem_of_target D.parentIn bu uv
    have uO : u ∈ O := (D.memO u).mpr uv
    have post := hdr_innermost C' verts D.edgeIn D.parentIn D.memO D.sort uO
    have lamC' := laminarity C' verts D.edgeIn D.parentIn D.memO D.sort
    cases hp : (KK C' verts O).hdr u with
    | none => exact (post.1.mp hp) b ((D.memO b).mpr bv) ⟨fun h => bne h.symm, lb⟩
    | some p =>
      obtain ⟨upne, lbp, inner⟩ := post.2 p hp
      have bp : C'.jungle.Anc b p := inner b ((D.memO b).mpr bv) (fun h => bne h.symm) lb
      have np : ¬ All p := by
        intro ap
        have : bodyOf' C' verts O All u = true := bodyOf'_true.mpr ⟨p, hp, ap⟩
        rw [bf] at this
        cases this
      have pO : p ∈ O := (lamC'.1 u p hp).2.2
      have lbpre_p := (lb_same (hcov p pO np)).mpr lbp
      have pc0 : C.jungle.Anc p c0 :=
        innerPre p ((D.memOc p).mpr ((D.memO p).mp pO)) upne lbpre_p
      have p'c0 : C'.jungle.Anc p c0 := (U.anc_nonorphan c0nm).mpr pc0
      have eq := ancestor_antisymm' (ancestor_trans' c0b bp) p'c0
      rw [← eq] at np
      exact np cc'.2.1
  -- an ancestor-or-self of `top` below `c0` is in `c0`'s post-state body
  have hc0 : ∀ w, C'.jungle.Anc c0 w → w ≠ c0 → AncO C'.jungle (some w) top →
      LocalBody C'.edge (C'.jungle.Anc c0) c0 w := by
    intro w c0w _ wt
    have c0t : AncO C'.jungle (some c0) top := ancO_trans (ancO_some.mpr c0w) wt
    -- `T(c0)` keeps its vertices: non-movers keep their ancestors, movers stay in `T'(top)`
    have hT : ∀ z, C.jungle.Anc c0 z → C'.jungle.Anc c0 z := by
      intro z cz
      by_cases mz : C.jungle.Anc y z
      · exact ancO_some.mp (ancO_trans c0t (U.movers_top d6 mz))
      · exact (U.anc_nonorphan mz).mpr cz
    -- so the pre-state witness of `u` survives up to its last use of the deleted edge
    have alive : ∀ z, Reach (inside C.edge (C.jungle.Anc c0)) u z →
        Reach (inside C'.edge (C'.jungle.Anc c0)) u z ∨
          Reach (inside C'.edge (C'.jungle.Anc c0)) y z := by
      intro z p
      induction p with
      | refl => exact Or.inl Reach.refl
      | @tail a b _ st ih =>
        by_cases dx : a = x ∧ b = y
        · exact Or.inr (by rw [dx.2]; exact Reach.refl)
        · have st' : inside C'.edge (C'.jungle.Anc c0) a b :=
            ⟨hT a st.1, hT b st.2.1, (U.edge' a b).mpr ⟨st.2.2, dx⟩⟩
          rcases ih with h | h
          · exact Or.inl (Reach.tail h st')
          · exact Or.inr (Reach.tail h st')
    rcases alive c0 lbpre.2 with h | h
    · exact absurd ⟨c0u, h⟩ (star c0 (ancestor_refl' C'.jungle c0) c0u (fun h' => uc0 h'.symm))
    · have wy : C'.jungle.Anc w y := ancO_some.mp (ancO_trans wt hy)
      exact ⟨c0w, reach_trans (tree_inside C' (fun z wz => ancestor_trans' c0w wz) wy) h⟩
  -- the witness dichotomy: the pre-state witness reaches `x` or a re-hung vertex first
  let W : Nat → Nat → Prop := fun a b => C'.edge a b ∧ C'.jungle.Anc c0 a ∧ a ≠ c0
  let W2 : Nat → Nat → Prop := fun a b =>
    C'.edge a b ∧ C'.jungle.Anc c0 a ∧ a ≠ c0 ∧ C'.jungle.Anc c0 b
  have w2w : ∀ a b, W2 a b → W a b := fun a b h => ⟨h.1, h.2.1, h.2.2.1⟩
  have walkc : ∀ w, Reach (inside C.edge (C.jungle.Anc c0)) u w →
      (∃ s, DelSeed C C' x y top s ∧ (C'.jungle.Anc c0 s ∨ ¬ C'.jungle.Anc s c0) ∧
        Reach W u s) ∨
      (¬ C.jungle.Anc y w ∧ C'.jungle.Anc c0 w ∧ w ≠ c0 ∧ Reach W2 u w) := by
    intro w p
    induction p with
    | refl => exact Or.inr ⟨um, c0u, fun h => uc0 h, Reach.refl⟩
    | @tail w w' _ st ih =>
      rcases ih with L | ⟨wm, c0w, wne, pw⟩
      · exact Or.inl L
      · by_cases dx : w = x ∧ w' = y
        · refine Or.inl ⟨x, Or.inl rfl, Or.inl (dx.1 ▸ c0w), ?_⟩
          rw [← dx.1]
          exact reach_mono w2w pw
        · have e' : C'.edge w w' := (U.edge' w w').mpr ⟨st.2.2, dx⟩
          by_cases mw' : C.jungle.Anc y w'
          · refine Or.inl ⟨w', Or.inr ⟨mw', U.movers_top d6 mw'⟩, Or.inr fun h => ?_,
              Reach.tail (reach_mono w2w pw) ⟨e', c0w, wne⟩⟩
            exact c0nm (ancestor_trans' mw' ((U.anc_nonorphan c0nm).mp h))
          · have c0w' : C'.jungle.Anc c0 w' := (U.anc_nonorphan mw').mpr st.2.1
            by_cases wc : w' = c0
            · exfalso
              have pin : Reach (inside C'.edge (C'.jungle.Anc c0)) u w :=
                reach_mono (fun a b h => ⟨h.2.1, h.2.2.2, h.1⟩) pw
              have full : Reach (inside C'.edge (C'.jungle.Anc c0)) u w' :=
                Reach.tail pin ⟨c0w, c0w', e'⟩
              rw [wc] at full
              exact star c0 (ancestor_refl' C'.jungle c0) c0u (fun h => uc0 h.symm)
                ⟨c0u, full⟩
            · exact Or.inr ⟨mw', c0w', wc, Reach.tail pw ⟨e', c0w, wne, c0w'⟩⟩
  rcases walkc c0 lbpre.2 with ⟨s, hs, hsc, walk⟩ | ⟨_, _, ne, _⟩
  · exact cone_complete C' top (DelSeed C C' x y top) c0 hc0 hs hsc c0u (fun h => uc0 h)
      star walk
  · exact absurd rfl ne

include D hsig hsig0 in
/-- **`thm:r5` (iii): the deletion sweep visits every stale vertex.**  Seeded with `x` and the
re-hung vertices inside `T'(top)`, pushing plain non-back predecessors and record sources that are
not ancestors-or-self of `top`, the sweep -- run to an empty worklist -- visits every vertex
unclaimed by the Phase-3 rebuild whose entry is a corrected stage. -/
theorem del_sweep_visits (U : DelUpdate C C' x y) {top : Option Nat}
    (hy : AncO C'.jungle top (some y))
    (d6 : ∀ u, C'.jungle.parent u ≠ C.jungle.parent u → AncO C'.jungle top (some u))
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p) (R : Nat → Prop)
    (nb : Nat → List Nat)
    (hraw : ∀ a b, C'.edge a b → ¬ C'.jungle.Anc b a → a ∈ nb b)
    (hrec : ∀ b f e, Records C'.edge (C'.jungle.Anc b) b f e → f ∈ nb b)
    (wl0 : List Nat) (hseed : ∀ s, DelSeed C C' x y top s → s ∈ wl0) (fuel : Nat)
    (hfin : (coneSweep nb (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, [])).1 = [])
    {u c0 : Nat} (uv : u ∈ verts)
    (bf : bodyOf' C' verts O All u = false)
    (e : mixMap C C' verts Oc O All sig u = some c0)
    (cc : corrOf O (fun p => All p ∧ R p) c0 = true) :
    u ∈ (coneSweep nb (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, [])).2 :=
  coneSweep_covers C' top (DelSeed C C' x y top) nb hraw hrec wl0 hseed fuel hfin u
    (del_stale_cone D All sig hsig hsig0 U hy d6 hcov R uv bf e cc)

include D hsig hsig0 hBk in
/-- **Phase 4 on the deletion side, assembled.**  Running the lift of `reg_phase4` over the vertices
visited by the cone sweep gives its lift clauses at every vertex, for any region `R` of corrected
stages: the visit hypothesis is discharged by `del_sweep_visits`. -/
theorem del_phase4 (U : DelUpdate C C' x y) {top : Option Nat}
    (hy : AncO C'.jungle top (some y))
    (d6 : ∀ u, C'.jungle.parent u ≠ C.jungle.parent u → AncO C'.jungle top (some u))
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F)
    (R Out : Nat → Prop)
    (hout : ∀ o c0, C'.jungle.Anc o c0 → R c0 → ¬ R o → Out o)
    (nb : Nat → List Nat)
    (hraw : ∀ a b, C'.edge a b → ¬ C'.jungle.Anc b a → a ∈ nb b)
    (hrec : ∀ b f e, Records C'.edge (C'.jungle.Anc b) b f e → f ∈ nb b)
    (wl0 : List Nat) (hseed : ∀ s, DelSeed C C' x y top s → s ∈ wl0) (fuel : Nat)
    (hfin : (coneSweep nb (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, [])).1 = [])
    {u : Nat} (uv : u ∈ verts) :
    Reg4 C C' verts Oc O All sig R Out F
      (coneSweep nb (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, [])).2 u :=
  reg_phase4 D All sig hsig hsig0 hBk hcov hB F hF R Out hout _ uv
    (fun bf _ e cc => del_sweep_visits D All sig hsig hsig0 U hy d6 hcov R nb hraw hrec wl0
      hseed fuel hfin uv bf e cc)

end

end LNF.Irreducible
