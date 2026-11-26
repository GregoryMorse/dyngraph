module

public import SccReach.Proof.DecImpl

/-! X09, part 1: the context of the final loop for a batch of deleted edges.

`DecCtx` (X02) speaks of one deleted edge `(x, y)`. For a batch the pairs `(u, t)` that are reachable in the graph `G1`
before the batch but not in `G` after it are described by two facts that hold for any set of deleted edges: the
first deleted edge on a path is reached from `u` inside `G` (`lost_src`), and `t` is reachable inside `G` from the target
of the last deleted edge (`lost_dst`). `LostCtx` is `DecCtx` with these two facts in place of the single edge. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- First lost edge: a `G1`-path that is not a `G`-path leaves `G` at a deleted edge reached from `u` inside `G`. -/
theorem first_lost {G1 G : Digraph n} {u t : Fin n} (p : G1.Reaches u t) :
    G.Reaches u t ∨ ∃ a b, G1.Edge a b ∧ ¬ G.Edge a b ∧ G.ReachesRefl u a := by
  induction p with
  | @edge y e =>
    by_cases h : G.Edge u y
    · exact Or.inl (Digraph.Reaches.edge h)
    · exact Or.inr ⟨u, y, e, h, Or.inl rfl⟩
  | @tail m t' pm e ih =>
    rcases ih with h | ⟨a, b, h1, h2, h3⟩
    · by_cases he : G.Edge m t'
      · exact Or.inl (h.tail he)
      · exact Or.inr ⟨m, t', e, he, Or.inr h⟩
    · exact Or.inr ⟨a, b, h1, h2, h3⟩

/-- Last lost edge: `t` is reachable inside `G` from the target of the last deleted edge of the path. -/
theorem last_lost {G1 G : Digraph n} {u t : Fin n} (p : G1.Reaches u t) :
    G.Reaches u t ∨ ∃ a b, G1.Edge a b ∧ ¬ G.Edge a b ∧ G.ReachesRefl b t := by
  induction p with
  | @edge y e =>
    by_cases h : G.Edge u y
    · exact Or.inl (Digraph.Reaches.edge h)
    · exact Or.inr ⟨u, y, e, h, Or.inl rfl⟩
  | @tail m t' pm e ih =>
    by_cases he : G.Edge m t'
    · rcases ih with h | ⟨a, b, h1, h2, h3⟩
      · exact Or.inl (h.tail he)
      · exact Or.inr ⟨a, b, h1, h2, Or.inr (Digraph.ReachesRefl.trans_reaches h3 (Digraph.Reaches.edge he))⟩
    · exact Or.inr ⟨m, t', e, he, Or.inl rfl⟩

/-- What the batch deletion has established when it reaches the final loop. `G1` is the graph before the batch (self-loops
already settled), `G` the graph after it; `seeds` is `allpreds`, `Rs` is `reachset`, `isOld r` says that the root `r` is a
component that was not rebuilt (its `reach` is the old one). -/
structure LostCtx (G1 G : Digraph n) (s : State n) (seeds Rs : VSet n) (isOld : Fin n → Prop) : Prop where
  le : G.Le G1
  fo : FindOK G s
  seed_root : ∀ q, q ∈ seeds → s.find q = q
  Rroot : ∀ z, z ∈ Rs → s.find z = z
  lost_src : ∀ u t, G1.Reaches u t → ¬ G.Reaches u t → ∃ a, G.ReachesRefl u a ∧ s.find a ∈ seeds
  lost_dst : ∀ u t, G1.Reaches u t → ¬ G.Reaches u t → s.find t ∈ Rs
  old : ∀ r, s.find r = r → isOld r → ∀ t, t ∈ s.reach r ↔ ∃ u, s.find u = r ∧ G1.Reaches u t
  new_seed : ∀ r, s.find r = r → ¬ isOld r → r ∈ seeds
  newH2 : ∀ r, s.find r = r → ¬ isOld r → ∀ t, (∃ u, s.find u = r ∧ G.Reaches u t) → t ∈ s.reach r
  newH3 : ∀ r, s.find r = r → ¬ isOld r → ∀ t, t ∈ s.reach r → ¬ (∃ u, s.find u = r ∧ G.Reaches u t) →
    s.find t ∈ Rs
  newH4 : ∀ r, s.find r = r → ¬ isOld r → ∀ t, t ∈ s.reach r → s.find t ∈ s.reach r

theorem LostCtx.passHyp {G1 G : Digraph n} {s : State n} {seeds Rs : VSet n} {isOld : Fin n → Prop}
    (C : LostCtx G1 G s seeds Rs isOld) : PassHyp G s (VSet.ofPred (VisIn G s seeds)) Rs := by
  have hle := C.le
  have hmono : ∀ u t, G.Reaches u t → G1.Reaches u t := fun u t p => p.mono hle
  refine ⟨C.fo, C.Rroot, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr hrV t
    have hold : isOld r := Classical.byContradiction fun h => hrV (VisIn.seed (C.new_seed r hr h))
    rw [C.old r hr hold t]
    constructor
    · rintro ⟨u, hu, p⟩
      refine ⟨u, hu, Classical.byContradiction fun hn => hrV ?_⟩
      obtain ⟨a, h1, h2⟩ := C.lost_src u t p hn
      exact (C.fo.visIn_iff C.seed_root r).2 ⟨s.find a, h2, u, a, hu, rfl, h1⟩
    · rintro ⟨u, hu, p⟩
      exact ⟨u, hu, hmono u t p⟩
  · intro r hr _ t ⟨u, hu, p⟩
    by_cases hold : isOld r
    · exact (C.old r hr hold t).2 ⟨u, hu, hmono u t p⟩
    · exact C.newH2 r hr hold t ⟨u, hu, p⟩
  · intro r hr _ t ht hnT
    by_cases hold : isOld r
    · obtain ⟨u, hu, p⟩ := (C.old r hr hold t).1 ht
      exact C.lost_dst u t p fun q => hnT ⟨u, hu, q⟩
    · exact C.newH3 r hr hold t ht hnT
  · intro r hr t ht
    by_cases hold : isOld r
    · obtain ⟨u, hu, p⟩ := (C.old r hr hold t).1 ht
      have h1 : G.ReachesRefl t (s.find t) :=
        ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 ((C.fo.find_same _ _).1 (C.fo.root_idem t).symm)).1
      exact (C.old r hr hold (s.find t)).2 ⟨u, hu, Digraph.Reaches.trans_refl p (h1.mono hle)⟩
    · exact C.newH4 r hr hold t ht
  · intro v hv
    have : VisIn G s seeds v := hv
    induction this with
    | seed h => exact C.seed_root _ h
    | up _ _ _ _ _ => exact C.fo.root_idem _

theorem LostCtx.final_inv_on {G1 G : Digraph n} {s : State n} {seeds Rs : VSet n} {isOld : Fin n → Prop}
    (C : LostCtx G1 G s seeds Rs isOld) {V : VSet n} (hV : ∀ v, v ∈ V ↔ VisIn G s seeds v) {rf : Fin n → VSet n}
    (hrf : RFSpecOn G s V Rs rf) {lr lv : List (Fin n)} (hlr : lr.Nodup) (hlv : lv.Nodup)
    (hmr : ∀ z, z ∈ lr ↔ z ∈ Rs) (hmv : ∀ v, v ∈ lv ↔ v ∈ V) : Inv G (finalPass rf lr lv s) := by
  have hVe : V = VSet.ofPred (VisIn G s seeds) := VSet.ext fun v => (hV v).trans VSet.mem_ofPred.symm
  subst hVe
  exact finalPass_inv C.passHyp hrf hlr hlv hmr (fun v => (hmv v).trans VSet.mem_ofPred)

end

end SccReach
