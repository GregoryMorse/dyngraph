module

public import SccReach.Proof.DecBR

/-! X09, part 3: the first loop of the released `do_dec_batch_reach_scc`.

```
for x, y in edges:
  if x == y:
    if x in sccs and len(sccs[x]) == 1: reach[x].remove(y)
    continue
  xcomp, ycomp = djs_scc.find(x), djs_scc.find(y)
  if xcomp == ycomp: rebuild[xcomp].add((x, y))
  else: allpreds.add(xcomp); reachset |= reach[ycomp]; reachset.add(ycomp)
```
`b1` is this loop as a fold over the edge list; `b1_spec` gives what it establishes: the self-loop removals are single-edge
deletions (X02) so the state is valid for the graph without the loops, and the three sets are as described. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- The variables of the first loop: `reach` (inside the state), `allpreds`, `reachset`, and the keys of `rebuild`. -/
structure B1 (n : Nat) where
  st : State n
  allpreds : VSet n
  reachset : VSet n
  rebuild : VSet n

/-- One iteration of the first loop. -/
@[expose] noncomputable def b1step (a : B1 n) (e : Fin n × Fin n) : B1 n :=
  if e.1 = e.2 then
    (if e.1 ∈ a.st.dom ∧ a.st.scc e.1 = {e.1} then { a with st := a.st.setReach e.1 (a.st.reach e.1 \ {e.2}) } else a)
  else if a.st.find e.1 = a.st.find e.2 then { a with rebuild := a.rebuild ∪ {a.st.find e.1} }
  else { a with allpreds := a.allpreds ∪ {a.st.find e.1},
                reachset := (a.reachset ∪ a.st.reach (a.st.find e.2)) ∪ {a.st.find e.2} }

/-- The first loop over the list of edges. -/
@[expose] noncomputable def b1 (st : State n) (es : List (Fin n × Fin n)) : B1 n :=
  es.foldl b1step ⟨st, ∅, ∅, ∅⟩

/-- The self-loops among the edges. -/
@[expose] def loopsOf (es : List (Fin n × Fin n)) : List (Fin n × Fin n) := es.filter fun e => decide (e.1 = e.2)

theorem Inv.mem_reach_or_root {G : Digraph n} {st : State n} (hI : Inv G st) {z : Fin n} (hz : st.find z = z) (v : Fin n) :
    (v = z ∨ v ∈ st.reach z) ↔ ∃ u, st.find u = z ∧ G.ReachesRefl u v := by
  have hd : z ∈ st.dom := (hI.dom_iff z).2 hz
  constructor
  · rintro (rfl | hv)
    · exact ⟨v, hz, Or.inl rfl⟩
    · obtain ⟨u, hu, p⟩ := (hI.reach_eq z hd v).1 hv
      exact ⟨u, hu, Or.inr p⟩
  · rintro ⟨u, hu, hr⟩
    rcases hr with rfl | p
    · by_cases e : u = z
      · exact Or.inl e
      · right
        have hs : G.SameSCC z u := (hI.find_same z u).1 (hz.trans hu.symm)
        rcases hs with rfl | ⟨p, _⟩
        · exact absurd rfl e
        · exact (hI.reach_eq z hd u).2 ⟨z, hz, p⟩
    · exact Or.inr ((hI.reach_eq z hd v).2 ⟨u, hu, p⟩)

/-- The invariant of the first loop after the prefix `done` of the edge list. -/
structure B1Inv (G0 : Digraph n) (st : State n) (done : List (Fin n × Fin n)) (a : B1 n) : Prop where
  find : a.st.find = st.find
  dom : a.st.dom = st.dom
  scc : a.st.scc = st.scc
  inv : Inv (delEdges G0 (loopsOf done)) a.st
  reach_ne : ∀ q t, t ≠ q → (t ∈ a.st.reach q ↔ t ∈ st.reach q)
  allpreds_iff : ∀ v, v ∈ a.allpreds ↔ ∃ x y, (x, y) ∈ done ∧ x ≠ y ∧ st.find x ≠ st.find y ∧ st.find x = v
  rebuild_iff : ∀ v, v ∈ a.rebuild ↔ ∃ x y, (x, y) ∈ done ∧ x ≠ y ∧ st.find x = st.find y ∧ st.find x = v
  reachset_cov : ∀ x y, (x, y) ∈ done → x ≠ y → st.find x ≠ st.find y → ∀ t,
    (t = st.find y ∨ t ∈ st.reach (st.find y)) → t ∈ a.reachset

theorem B1Inv.init {G0 : Digraph n} {st : State n} (hI : Inv G0 st) : B1Inv G0 st [] ⟨st, ∅, ∅, ∅⟩ where
  find := rfl
  dom := rfl
  scc := rfl
  inv := hI
  reach_ne := fun _ _ _ => Iff.rfl
  allpreds_iff := fun v => by simp
  rebuild_iff := fun v => by simp
  reachset_cov := fun x y hxy => by simp at hxy

theorem loopsOf_append_ne (done : List (Fin n × Fin n)) {x y : Fin n} (h : x ≠ y) :
    loopsOf (done ++ [(x, y)]) = loopsOf done := by
  simp [loopsOf, List.filter_append, h]

theorem loopsOf_append_eq (done : List (Fin n × Fin n)) (x : Fin n) :
    loopsOf (done ++ [(x, x)]) = loopsOf done ++ [(x, x)] := by
  simp [loopsOf, List.filter_append]

theorem ex_append {done : List (Fin n × Fin n)} (P : Fin n → Fin n → Prop) (e : Fin n × Fin n) :
    (∃ x y, (x, y) ∈ done ++ [e] ∧ P x y) ↔ (∃ x y, (x, y) ∈ done ∧ P x y) ∨ P e.1 e.2 := by
  constructor
  · rintro ⟨x, y, hm, hp⟩
    rcases List.mem_append.1 hm with hm | hm
    · exact Or.inl ⟨x, y, hm, hp⟩
    · have := List.mem_singleton.1 hm
      right
      rw [← this]
      exact hp
  · rintro (⟨x, y, hm, hp⟩ | hp)
    · exact ⟨x, y, List.mem_append_left _ hm, hp⟩
    · exact ⟨e.1, e.2, List.mem_append_right _ (List.mem_singleton.2 rfl), hp⟩

theorem B1Inv.step {G0 : Digraph n} {st : State n} {done : List (Fin n × Fin n)} {a : B1 n} (h : B1Inv G0 st done a)
    (e : Fin n × Fin n) : B1Inv G0 st (done ++ [e]) (b1step a e) := by
  rcases e with ⟨x, y⟩
  have hf : ∀ w, a.st.find w = st.find w := fun w => congrFun h.find w
  have hAP : ∀ v, (∃ x' y', (x', y') ∈ done ++ [(x, y)] ∧ x' ≠ y' ∧ st.find x' ≠ st.find y' ∧ st.find x' = v) ↔
      (∃ x' y', (x', y') ∈ done ∧ x' ≠ y' ∧ st.find x' ≠ st.find y' ∧ st.find x' = v) ∨
        (x ≠ y ∧ st.find x ≠ st.find y ∧ st.find x = v) :=
    fun v => ex_append (fun x' y' => x' ≠ y' ∧ st.find x' ≠ st.find y' ∧ st.find x' = v) (x, y)
  have hRB : ∀ v, (∃ x' y', (x', y') ∈ done ++ [(x, y)] ∧ x' ≠ y' ∧ st.find x' = st.find y' ∧ st.find x' = v) ↔
      (∃ x' y', (x', y') ∈ done ∧ x' ≠ y' ∧ st.find x' = st.find y' ∧ st.find x' = v) ∨
        (x ≠ y ∧ st.find x = st.find y ∧ st.find x = v) :=
    fun v => ex_append (fun x' y' => x' ≠ y' ∧ st.find x' = st.find y' ∧ st.find x' = v) (x, y)
  have hmem : ∀ p : Fin n × Fin n, p ∈ done ++ [(x, y)] → p ∈ done ∨ p = (x, y) := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr (List.mem_singleton.1 hp)
  by_cases hxy : x = y
  · subst hxy
    have hAP' : ∀ v, (∃ x' y', (x', y') ∈ done ++ [(x, x)] ∧ x' ≠ y' ∧ st.find x' ≠ st.find y' ∧ st.find x' = v) ↔
        (∃ x' y', (x', y') ∈ done ∧ x' ≠ y' ∧ st.find x' ≠ st.find y' ∧ st.find x' = v) := fun v =>
      (hAP v).trans ⟨fun hh => hh.elim id (fun hh => absurd rfl hh.1), Or.inl⟩
    have hRB' : ∀ v, (∃ x' y', (x', y') ∈ done ++ [(x, x)] ∧ x' ≠ y' ∧ st.find x' = st.find y' ∧ st.find x' = v) ↔
        (∃ x' y', (x', y') ∈ done ∧ x' ≠ y' ∧ st.find x' = st.find y' ∧ st.find x' = v) := fun v =>
      (hRB v).trans ⟨fun hh => hh.elim id (fun hh => absurd rfl hh.1), Or.inl⟩
    have hcov' : ∀ x' y', (x', y') ∈ done ++ [(x, x)] → x' ≠ y' → st.find x' ≠ st.find y' → ∀ t,
        (t = st.find y' ∨ t ∈ st.reach (st.find y')) → t ∈ a.reachset := by
      intro x' y' hm hne hne' t ht
      rcases hmem _ hm with hm | hm
      · exact h.reachset_cov x' y' hm hne hne' t ht
      · exact absurd (by rw [(Prod.mk.inj hm).1, (Prod.mk.inj hm).2]) hne
    by_cases hs : x ∈ a.st.dom ∧ a.st.scc x = {x}
    · have hb : b1step a (x, x) = { a with st := a.st.setReach x (a.st.reach x \ {x}) } := by
        simp [b1step, hs.1, hs.2]
      rw [hb]
      refine
      { find := h.find
        dom := h.dom
        scc := h.scc
        inv := ?_
        reach_ne := fun q t ht => ?_
        allpreds_iff := fun v => (h.allpreds_iff v).trans (hAP' v).symm
        rebuild_iff := fun v => (h.rebuild_iff v).trans (hRB' v).symm
        reachset_cov := hcov' }
      · rw [loopsOf_append_eq, delEdges_append]
        exact loopTrivial_inv h.inv rfl hs.1 hs.2
      · show t ∈ (if q = x then a.st.reach x \ {x} else a.st.reach q) ↔ _
        by_cases hq : q = x
        · subst hq
          rw [if_pos rfl, ← h.reach_ne q t ht]
          simp [ht]
        · rw [if_neg hq]; exact h.reach_ne q t ht
    · have hb : b1step a (x, x) = a := by
        simp [b1step, hs]
      rw [hb]
      refine
      { find := h.find
        dom := h.dom
        scc := h.scc
        inv := ?_
        reach_ne := h.reach_ne
        allpreds_iff := fun v => (h.allpreds_iff v).trans (hAP' v).symm
        rebuild_iff := fun v => (h.rebuild_iff v).trans (hRB' v).symm
        reachset_cov := hcov' }
      · rw [loopsOf_append_eq, delEdges_append]
        exact loopOther_inv h.inv rfl hs
  · have hloops : loopsOf (done ++ [(x, y)]) = loopsOf done := loopsOf_append_ne done hxy
    by_cases hint : st.find x = st.find y
    · have hb : b1step a (x, y) = { a with rebuild := a.rebuild ∪ {a.st.find x} } := by
        have : a.st.find x = a.st.find y := by rw [hf, hf]; exact hint
        simp [b1step, hxy, this]
      rw [hb]
      refine
      { find := h.find
        dom := h.dom
        scc := h.scc
        inv := by rw [hloops]; exact h.inv
        reach_ne := h.reach_ne
        allpreds_iff := fun v => (h.allpreds_iff v).trans ?_
        rebuild_iff := fun v => ?_
        reachset_cov := fun x' y' hm hne hne' t ht => ?_ }
      · exact ((hAP v).trans ⟨fun hh => hh.elim id (fun hh => absurd hint hh.2.1), Or.inl⟩).symm
      · show v ∈ a.rebuild ∪ {a.st.find x} ↔ _
        rw [VSet.mem_union, VSet.mem_singleton, h.rebuild_iff v, hRB v, hf x]
        constructor
        · rintro (hh | hh)
          · exact Or.inl hh
          · exact Or.inr ⟨hxy, hint, hh.symm⟩
        · rintro (hh | hh)
          · exact Or.inl hh
          · exact Or.inr hh.2.2.symm
      · rcases hmem _ hm with hm | hm
        · exact h.reachset_cov x' y' hm hne hne' t ht
        · exact absurd (by rw [(Prod.mk.inj hm).1, (Prod.mk.inj hm).2]; exact hint) hne'
    · have hb : b1step a (x, y) = ({ a with allpreds := a.allpreds ∪ {a.st.find x}, reachset := (a.reachset ∪ a.st.reach (a.st.find y)) ∪ {a.st.find y} } : B1 n) := by
        have : ¬ a.st.find x = a.st.find y := by rw [hf, hf]; exact hint
        simp [b1step, hxy, this]
      rw [hb]
      refine
      { find := h.find
        dom := h.dom
        scc := h.scc
        inv := by rw [hloops]; exact h.inv
        reach_ne := h.reach_ne
        allpreds_iff := fun v => ?_
        rebuild_iff := fun v => (h.rebuild_iff v).trans ?_
        reachset_cov := fun x' y' hm hne hne' t ht => ?_ }
      · show v ∈ a.allpreds ∪ {a.st.find x} ↔ _
        rw [VSet.mem_union, VSet.mem_singleton, h.allpreds_iff v, hAP v, hf x]
        constructor
        · rintro (hh | hh)
          · exact Or.inl hh
          · exact Or.inr ⟨hxy, hint, hh.symm⟩
        · rintro (hh | hh)
          · exact Or.inl hh
          · exact Or.inr hh.2.2.symm
      · exact ((hRB v).trans ⟨fun hh => hh.elim id (fun hh => absurd hh.2.1 hint), Or.inl⟩).symm
      · show t ∈ (a.reachset ∪ a.st.reach (a.st.find y)) ∪ {a.st.find y}
        rcases hmem _ hm with hm | hm
        · exact VSet.mem_union.2 (Or.inl (VSet.mem_union.2 (Or.inl (h.reachset_cov x' y' hm hne hne' t ht))))
        · have hy : y' = y := (Prod.mk.inj hm).2
          rw [hy] at ht
          rw [hf y]
          rcases ht with ht | ht
          · exact VSet.mem_union.2 (Or.inr ht)
          · by_cases hty : t = st.find y
            · exact VSet.mem_union.2 (Or.inr hty)
            · exact VSet.mem_union.2 (Or.inl (VSet.mem_union.2 (Or.inr ((h.reach_ne _ t hty).2 ht))))

/-- The first loop: its result for the whole list. -/
theorem b1_spec {G0 : Digraph n} {st : State n} (hI : Inv G0 st) (es : List (Fin n × Fin n)) :
    B1Inv G0 st es (b1 st es) := by
  have key : ∀ (l done : List (Fin n × Fin n)) (a : B1 n), B1Inv G0 st done a →
      B1Inv G0 st (done ++ l) (l.foldl b1step a) := by
    intro l
    induction l with
    | nil => intro done a h; simpa using h
    | cons e l ih =>
      intro done a h
      have := ih (done ++ [e]) (b1step a e) (h.step e)
      simpa [List.append_assoc] using this
  have := key es [] ⟨st, ∅, ∅, ∅⟩ (B1Inv.init hI)
  simpa [b1] using this

end

end SccReach
