module

public import SccReach.Proof.AddImpl
public import SccReach.Appendix.BatchInsert

/-! X19, part 1: the first loop of the repaired `do_inc_batch_reach_scc` (erratum E28).

The repaired function classifies the batch (`ib1`): a self-loop `(x, x)` with `x` a root adds `x` to `reach[x]`; an edge inside
one component is skipped; every other edge contributes the pair `(find x, find y)` to the set `edgesprop` (the repair of E28
removes the second set `edgescomp` and the loop that merged along it with stale reachability: every cross edge now goes to the
Nuutila call). `E p` is the set of `q` with `(p, q)` in `edgesprop`.

`ib1_spec`: from a valid state for `G0` the loop produces a state valid for `G1`, `G0` plus the loops and the edges inside
components of the batch, with the same union-find, and `E` holds exactly the root pairs of the cross edges. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- The variables of the first loop: the state (with the self-loops entered) and `edgesprop`. -/
structure IB1 (n : Nat) where
  st : State n
  E : Fin n → VSet n

/-- One iteration of the first loop. -/
@[expose] noncomputable def ib1step (a : IB1 n) (e : Fin n × Fin n) : IB1 n :=
  if e.1 = e.2 then
    (if e.1 ∈ a.st.dom then { a with st := a.st.setReach e.1 (a.st.reach e.1 ∪ {e.2}) } else a)
  else if a.st.find e.1 = a.st.find e.2 then a
  else { a with E := fun p => if p = a.st.find e.1 then a.E p ∪ {a.st.find e.2} else a.E p }

/-- The first loop over the list of edges. -/
@[expose] noncomputable def ib1 (st : State n) (es : List (Fin n × Fin n)) : IB1 n :=
  es.foldl ib1step ⟨st, fun _ => ∅⟩

/-- `G0` plus the edges of `done` that lie inside a component of `st` (self-loops included). -/
@[expose] def innerG (G0 : Digraph n) (st : State n) (done : List (Fin n × Fin n)) : Digraph n :=
  G0.addAll fun x y => (x, y) ∈ done ∧ st.find x = st.find y

theorem Inv.of_edge_iff {G H : Digraph n} {st : State n} (h : Inv G st) (e : ∀ x y, H.Edge x y ↔ G.Edge x y) :
    Inv H st := by
  have : H = G := Digraph.ext e
  subst this
  exact h

/-- The invariant of the first loop after the prefix `done`. -/
structure IB1Inv (G0 : Digraph n) (st : State n) (done : List (Fin n × Fin n)) (a : IB1 n) : Prop where
  find : a.st.find = st.find
  dom : a.st.dom = st.dom
  scc : a.st.scc = st.scc
  inv : Inv (innerG G0 st done) a.st
  E_iff : ∀ p q, q ∈ a.E p ↔ ∃ x y, (x, y) ∈ done ∧ st.find x ≠ st.find y ∧ st.find x = p ∧ st.find y = q

theorem IB1Inv.init {G0 : Digraph n} {st : State n} (hI : Inv G0 st) : IB1Inv G0 st [] ⟨st, fun _ => ∅⟩ where
  find := rfl
  dom := rfl
  scc := rfl
  inv := hI.of_edge_iff fun x y => by
    show (innerG G0 st []).Edge x y ↔ G0.Edge x y
    unfold innerG
    show (G0.Edge x y ∨ ((x, y) ∈ ([] : List (Fin n × Fin n)) ∧ _)) ↔ _
    simp
  E_iff := fun p q => by simp

theorem IB1Inv.step {G0 : Digraph n} {st : State n} {done : List (Fin n × Fin n)} {a : IB1 n}
    (h : IB1Inv G0 st done a) (e : Fin n × Fin n) : IB1Inv G0 st (done ++ [e]) (ib1step a e) := by
  obtain ⟨x, y⟩ := e
  have hmem : ∀ u v, (u, v) ∈ done ++ [(x, y)] ↔ (u, v) ∈ done ∨ (u = x ∧ v = y) := by
    intro u v
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
  have hedge : ∀ u v, (innerG G0 st (done ++ [(x, y)])).Edge u v ↔
      (innerG G0 st done).Edge u v ∨ ((u = x ∧ v = y) ∧ st.find x = st.find y) := by
    intro u v
    show (G0.Edge u v ∨ ((u, v) ∈ done ++ [(x, y)] ∧ st.find u = st.find v)) ↔
      ((G0.Edge u v ∨ ((u, v) ∈ done ∧ st.find u = st.find v)) ∨ ((u = x ∧ v = y) ∧ st.find x = st.find y))
    rw [hmem]
    constructor
    · rintro (h1 | ⟨h1 | ⟨rfl, rfl⟩, h2⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨⟨rfl, rfl⟩, h2⟩
    · rintro ((h1 | ⟨h1, h2⟩) | ⟨⟨rfl, rfl⟩, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨Or.inl h1, h2⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, h2⟩
  by_cases hxy : x = y
  · subst hxy
    have hedge' : ∀ u v, (innerG G0 st (done ++ [(x, x)])).Edge u v ↔
        ((innerG G0 st done).insertEdge x x).Edge u v := by
      intro u v
      rw [hedge, Digraph.edge_insertEdge]
      constructor
      · rintro (h1 | ⟨h1, _⟩)
        · exact Or.inl h1
        · exact Or.inr h1
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr ⟨h1, rfl⟩
    have hEk : ∀ p q, (∃ u v, (u, v) ∈ done ∧ st.find u ≠ st.find v ∧ st.find u = p ∧ st.find v = q) ↔
        (∃ u v, (u, v) ∈ done ++ [(x, x)] ∧ st.find u ≠ st.find v ∧ st.find u = p ∧ st.find v = q) := by
      intro p q
      constructor
      · rintro ⟨u, v, hm, hn, hp, hq⟩
        exact ⟨u, v, List.mem_append_left _ hm, hn, hp, hq⟩
      · rintro ⟨u, v, hm, hn, hp, hq⟩
        rcases (hmem u v).1 hm with hm | ⟨rfl, rfl⟩
        · exact ⟨u, v, hm, hn, hp, hq⟩
        · exact absurd rfl hn
    by_cases hx : x ∈ a.st.dom
    · have hs : ib1step a (x, x) = { a with st := a.st.setReach x (a.st.reach x ∪ {x}) } := by
        simp [ib1step, hx]
      rw [hs]
      refine ⟨h.find, h.dom, h.scc, ?_, fun p q => (h.E_iff p q).trans (hEk p q)⟩
      exact (h.inv.loop_root hx).of_edge_iff hedge'
    · have hs : ib1step a (x, x) = a := by simp [ib1step, hx]
      rw [hs]
      refine ⟨h.find, h.dom, h.scc, ?_, ?_⟩
      · exact (h.inv.loop_nonroot hx).of_edge_iff hedge'
      · intro p q
        rw [h.E_iff]
        constructor
        · rintro ⟨u, v, hm, hn, hp, hq⟩
          exact ⟨u, v, List.mem_append_left _ hm, hn, hp, hq⟩
        · rintro ⟨u, v, hm, hn, hp, hq⟩
          rcases (hmem u v).1 hm with hm | ⟨rfl, rfl⟩
          · exact ⟨u, v, hm, hn, hp, hq⟩
          · exact absurd rfl hn
  · by_cases hs : a.st.find x = a.st.find y
    · have hs' : st.find x = st.find y := by rw [← h.find]; exact hs
      have hst : ib1step a (x, y) = a := by simp [ib1step, hxy, hs]
      rw [hst]
      refine ⟨h.find, h.dom, h.scc, ?_, ?_⟩
      · -- the new edge is redundant: its ends are in one component
        have hsame : (innerG G0 st done).SameSCC x y := (h.inv.find_same x y).1 hs
        have hr : (innerG G0 st done).Reaches x y := by
          rcases hsame with h1 | ⟨h1, _⟩
          · exact absurd h1 hxy
          · exact h1
        have hG : innerG G0 st (done ++ [(x, y)]) = (innerG G0 st done).addAll (fun u v => u = x ∧ v = y) := by
          apply Digraph.ext
          intro u v
          rw [hedge]
          show _ ↔ ((innerG G0 st done).Edge u v ∨ (u = x ∧ v = y))
          constructor
          · rintro (h1 | ⟨h1, _⟩)
            · exact Or.inl h1
            · exact Or.inr h1
          · rintro (h1 | h1)
            · exact Or.inl h1
            · exact Or.inr ⟨h1, hs'⟩
        rw [hG]
        refine h.inv.of_reaches_iff fun u v => ?_
        exact Appendix.BatchInsert.reaches_addAll_redundant _ _ (fun u v huv => huv.1 ▸ huv.2 ▸ hr)
      · intro p q
        rw [h.E_iff]
        constructor
        · rintro ⟨u, v, hm, hn, hp, hq⟩
          exact ⟨u, v, List.mem_append_left _ hm, hn, hp, hq⟩
        · rintro ⟨u, v, hm, hn, hp, hq⟩
          rcases (hmem u v).1 hm with hm | ⟨rfl, rfl⟩
          · exact ⟨u, v, hm, hn, hp, hq⟩
          · exact absurd hs' hn
    · have hs' : st.find x ≠ st.find y := by rw [← h.find]; exact hs
      have hst : ib1step a (x, y) =
          { a with E := fun p => if p = a.st.find x then a.E p ∪ {a.st.find y} else a.E p } := by
        simp [ib1step, hxy, hs]
      rw [hst]
      refine ⟨h.find, h.dom, h.scc, ?_, ?_⟩
      · refine h.inv.of_edge_iff fun u v => ?_
        rw [hedge]
        constructor
        · rintro (h1 | ⟨_, h2⟩)
          · exact h1
          · exact absurd h2 hs'
        · intro h1
          exact Or.inl h1
      · intro p q
        show q ∈ (if p = a.st.find x then a.E p ∪ {a.st.find y} else a.E p) ↔ _
        rw [h.find]
        by_cases hp : p = st.find x
        · subst hp
          rw [if_pos rfl, VSet.mem_union, VSet.mem_singleton, h.E_iff]
          constructor
          · rintro (⟨u, v, hm, hn, hp, hq⟩ | rfl)
            · exact ⟨u, v, List.mem_append_left _ hm, hn, hp, hq⟩
            · exact ⟨x, y, (hmem x y).2 (Or.inr ⟨rfl, rfl⟩), hs', rfl, rfl⟩
          · rintro ⟨u, v, hm, hn, hp, hq⟩
            rcases (hmem u v).1 hm with hm | ⟨rfl, rfl⟩
            · exact Or.inl ⟨u, v, hm, hn, hp, hq⟩
            · exact Or.inr hq.symm
        · rw [if_neg hp, h.E_iff]
          constructor
          · rintro ⟨u, v, hm, hn, hp', hq⟩
            exact ⟨u, v, List.mem_append_left _ hm, hn, hp', hq⟩
          · rintro ⟨u, v, hm, hn, hp', hq⟩
            rcases (hmem u v).1 hm with hm | ⟨rfl, rfl⟩
            · exact ⟨u, v, hm, hn, hp', hq⟩
            · exact absurd hp'.symm hp

theorem IB1Inv.fold {G0 : Digraph n} {st : State n} (es : List (Fin n × Fin n)) :
    ∀ (done : List (Fin n × Fin n)) (a : IB1 n), IB1Inv G0 st done a → IB1Inv G0 st (done ++ es) (es.foldl ib1step a) := by
  induction es with
  | nil => intro done a h; simpa using h
  | cons e es ih =>
    intro done a h
    have := ih (done ++ [e]) (ib1step a e) (h.step e)
    simpa [List.append_assoc] using this

/-- **The first loop.** -/
theorem ib1_spec {G0 : Digraph n} {st : State n} (hI : Inv G0 st) (es : List (Fin n × Fin n)) :
    IB1Inv G0 st es (ib1 st es) := by
  have := IB1Inv.fold es [] _ (IB1Inv.init hI)
  simpa [ib1] using this

end

end SccReach
