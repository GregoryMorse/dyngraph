module

public import SccReach.Basic.SCC

/-! X08: the memoised depth-first search `reachFrom` of the released deletion (and batch deletion), as a small-step machine
over an abstract neighbour function.

Released code (`sccreach.py`, the loop `for r in reachset` after `reachFrom = {}`):

```
for r in reachset:
  if r in reachFrom: continue
  reachFrom[r] = set()
  stack = [(r, z) for z in nb(r)]
  while len(stack) != 0:
    r, v = stack.pop()
    if not v in reachFrom: stack.append((r, v)); reachFrom[v] = set(); stack.extend([(v, z) for z in nb(v)]); continue
    if v in reachFrom[r]: continue
    if v in visited: reachFrom[r].add(v)
    if v in reachFrom: reachFrom[r] |= reachFrom[v]; continue
```

with `nb(v) = {find(z) | u in sccs[v], z in pred[u]}`. The machine `step` transcribes the body of the `while` (the last four
lines are dead code in the released text: `v in reachFrom` always holds there). Termination holds for every `nb`
(`halts`); the result is the set of visited vertices reachable in `>= 1` steps when the relation `nb` has no cycle through two
distinct vertices (`run_spec`). -/

namespace SccReach

public section

namespace MemoDFS

open Classical

variable {n : Nat}

/-- The graph of the neighbour function: `x -> y` when `y in nb x`. -/
@[expose] def cg (nb : Fin n → List (Fin n)) : Digraph n := fun x => VSet.ofPred fun y => y ∈ nb x

theorem cg_edge (nb : Fin n → List (Fin n)) (x y : Fin n) : (cg nb).Edge x y ↔ y ∈ nb x := Iff.rfl

/-- `reachFrom`: a partial map (a Python dict) from vertices to sets. -/
abbrev RF (n : Nat) := Fin n → Option (VSet n)

/-- A configuration: the stack of pairs `(r, v)` (top first) and the dict. -/
structure Cfg (n : Nat) where
  stack : List (Fin n × Fin n)
  rf : RF n

@[expose] def setRF (rf : RF n) (x : Fin n) (S : Option (VSet n)) : RF n := fun y => if y = x then S else rf y

/-- The set `reachFrom[x]` (empty when absent). -/
@[expose] def Sx (rf : RF n) (x : Fin n) : VSet n := (rf x).getD ∅

/-- `{v}` if `v in visited`, else the empty set. -/
@[expose] def visSet (V : VSet n) (v : Fin n) : VSet n := if v ∈ V then {v} else ∅

/-- `reachFrom[r] | {v if v in visited} | reachFrom[v]`. -/
@[expose] def absorbSet (V : VSet n) (Sr : VSet n) (v : Fin n) (Sv : VSet n) : VSet n := (Sr ∪ visSet V v) ∪ Sv

/-- One iteration of the `while` loop; `none` when the stack is empty. -/
@[expose] noncomputable def step (nb : Fin n → List (Fin n)) (V : VSet n) : Cfg n → Option (Cfg n)
  | ⟨[], _⟩ => none
  | ⟨(r, v) :: K, rf⟩ =>
    match rf v with
    | none => some ⟨(nb v).map (fun z => (v, z)) ++ (r, v) :: K, setRF rf v (some ∅)⟩
    | some Sv =>
      if v ∈ Sx rf r then some ⟨K, rf⟩
      else some ⟨K, setRF rf r (some (absorbSet V (Sx rf r) v Sv))⟩

/-- Reflexive-transitive closure of `step`. -/
inductive MS (nb : Fin n → List (Fin n)) (V : VSet n) : Cfg n → Cfg n → Prop
  | refl (c : Cfg n) : MS nb V c c
  | step {c c' c'' : Cfg n} : step nb V c = some c' → MS nb V c' c'' → MS nb V c c''

/-- The outer loop `for r in reachset`, one halting run of the `while` loop per new root. -/
inductive Run (nb : Fin n → List (Fin n)) (V : VSet n) : List (Fin n) → RF n → RF n → Prop
  | nil {rf : RF n} : Run nb V [] rf rf
  | skip {r : Fin n} {rs : List (Fin n)} {rf rf' : RF n} :
      rf r ≠ none → Run nb V rs rf rf' → Run nb V (r :: rs) rf rf'
  | go {r : Fin n} {rs : List (Fin n)} {rf rf1 rf' : RF n} :
      rf r = none →
      MS nb V ⟨(nb r).map (fun z => (r, z)), setRF rf r (some ∅)⟩ ⟨[], rf1⟩ →
      Run nb V rs rf1 rf' → Run nb V (r :: rs) rf rf'

/-! ### Basic facts -/

theorem setRF_same (rf : RF n) (x : Fin n) (S : Option (VSet n)) : setRF rf x S x = S := by simp [setRF]

theorem setRF_ne (rf : RF n) {x y : Fin n} (S : Option (VSet n)) (h : y ≠ x) : setRF rf x S y = rf y := by
  simp [setRF, h]

theorem Sx_setRF_same (rf : RF n) (x : Fin n) (S : VSet n) : Sx (setRF rf x (some S)) x = S := by
  simp [Sx, setRF]

theorem Sx_setRF_ne (rf : RF n) {x y : Fin n} (S : Option (VSet n)) (h : y ≠ x) :
    Sx (setRF rf x S) y = Sx rf y := by
  simp [Sx, setRF, h]

theorem mem_visSet {V : VSet n} {v u : Fin n} : u ∈ visSet V v ↔ u = v ∧ v ∈ V := by
  unfold visSet
  by_cases h : v ∈ V
  · simp [h]
  · simp [h]

theorem mem_absorbSet {V : VSet n} {Sr Sv : VSet n} {v u : Fin n} :
    u ∈ absorbSet V Sr v Sv ↔ (u ∈ Sr ∨ (u = v ∧ v ∈ V)) ∨ u ∈ Sv := by
  unfold absorbSet
  rw [VSet.mem_union, VSet.mem_union, mem_visSet]

/-- `x` has no pending entry in the stack. -/
@[expose] def settled (K : List (Fin n × Fin n)) (x : Fin n) : Prop := ∀ z, (x, z) ∉ K

/-- `y` is accounted for in `x`: present in `S x`, and `S y` absorbed once `y` is settled. -/
@[expose] def Sat (V : VSet n) (K : List (Fin n × Fin n)) (rf : RF n) (x y : Fin n) : Prop :=
  rf y ≠ none ∧ (y ∈ V → y ∈ Sx rf x) ∧ (y = x ∨ (settled K y ∧ ∀ w, w ∈ Sx rf y → w ∈ Sx rf x))

/-- The invariant of the machine. -/
structure Inv (nb : Fin n → List (Fin n)) (V : VSet n) (K : List (Fin n × Fin n)) (rf : RF n) : Prop where
  sound : ∀ x S, rf x = some S → ∀ u, u ∈ S → u ∈ V ∧ (cg nb).Reaches x u
  frozen : ∀ x, rf x ≠ none → ∀ u, u ∈ Sx rf x → u = x ∨ (rf u ≠ none ∧ settled K u)
  closed : ∀ x, rf x ≠ none → ∀ u, u ∈ Sx rf x → u ≠ x → ∀ w, w ∈ Sx rf u → w ∈ Sx rf x
  entries : ∀ e ∈ K, rf e.1 ≠ none ∧ e.2 ∈ nb e.1
  chain : K.Pairwise (fun e e' => (cg nb).ReachesRefl e'.1 e.1)
  pend : ∀ x, rf x ≠ none → ∀ y, y ∈ nb x → Sat V K rf x y ∨ (x, y) ∈ K

/-- The relation `nb` has no cycle through two distinct vertices. -/
@[expose] def NoCycle (nb : Fin n → List (Fin n)) : Prop :=
  ∀ x u, u ∈ nb x → (cg nb).ReachesRefl u x → u = x

section inv

variable {nb : Fin n → List (Fin n)} {V : VSet n}

/-- Allocation of a new vertex `v` (first visit, or the start of a root): its neighbours are pushed. -/
theorem Inv.alloc {S0 : List (Fin n × Fin n)} {rf : RF n} (h : Inv nb V S0 rf) {v : Fin n} (hv : rf v = none)
    (hlink : ∀ e ∈ S0, (cg nb).ReachesRefl e.1 v) :
    Inv nb V ((nb v).map (fun z => (v, z)) ++ S0) (setRF rf v (some ∅)) := by
  have hset : ∀ x, x ≠ v → setRF rf v (some ∅) x = rf x := fun x hx => setRF_ne rf _ hx
  have hSx : ∀ x, x ≠ v → Sx (setRF rf v (some ∅)) x = Sx rf x := fun x hx => Sx_setRF_ne rf _ hx
  have hne : ∀ x, rf x ≠ none → x ≠ v := fun x hx e => hx (e ▸ hv)
  have hsettle : ∀ u, u ≠ v → settled S0 u → settled ((nb v).map (fun z => (v, z)) ++ S0) u := by
    intro u hu hs z hz
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨z', _, e⟩ := List.mem_map.1 hz
      exact hu (by have := congrArg Prod.fst e; simpa using this.symm)
    · exact hs z hz
  have hsettle' : ∀ u, u ≠ v → settled ((nb v).map (fun z => (v, z)) ++ S0) u → settled S0 u := by
    intro u hu hs z hz
    exact hs z (List.mem_append_right _ hz)
  refine
  { sound := fun x S hx u hu => ?_
    frozen := fun x hx u hu => ?_
    closed := fun x hx u hu hux w hw => ?_
    entries := fun e he => ?_
    chain := ?_
    pend := fun x hx y hy => ?_ }
  · by_cases e : x = v
    · subst e
      rw [setRF_same] at hx
      cases hx
      exact absurd hu (by simp)
    · rw [hset x e] at hx
      exact h.sound x S hx u hu
  · by_cases e : x = v
    · subst e
      rw [Sx_setRF_same] at hu
      exact absurd hu (by simp)
    · rw [hSx x e] at hu
      have hx' : rf x ≠ none := by rwa [hset x e] at hx
      rcases h.frozen x hx' u hu with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · have huv : u ≠ v := hne u h1
        exact Or.inr ⟨by rw [hset u huv]; exact h1, hsettle u huv h2⟩
  · by_cases e : x = v
    · subst e
      rw [Sx_setRF_same] at hu
      exact absurd hu (by simp)
    · rw [hSx x e] at hu
      have hx' : rf x ≠ none := by rwa [hset x e] at hx
      have hu' : u ≠ v := by
        rcases h.frozen x hx' u hu with h1 | ⟨h1, _⟩
        · rw [h1]; exact e
        · exact hne u h1
      rw [hSx u hu'] at hw
      rw [hSx x e]
      exact h.closed x hx' u hu hux w hw
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨z, hz, e⟩ := List.mem_map.1 he
      subst e
      exact ⟨by rw [setRF_same]; simp, hz⟩
    · obtain ⟨h1, h2⟩ := h.entries e he
      refine ⟨?_, h2⟩
      by_cases e' : e.1 = v
      · rw [e', setRF_same]; simp
      · rw [hset _ e']; exact h1
  · rw [List.pairwise_append]
    refine ⟨?_, h.chain, ?_⟩
    · rw [List.pairwise_map]
      generalize nb v = l
      induction l with
      | nil => exact List.Pairwise.nil
      | cons a l ih => exact List.Pairwise.cons (fun _ _ => Or.inl rfl) ih
    · intro a ha b hb
      obtain ⟨z, _, e⟩ := List.mem_map.1 ha
      subst e
      exact hlink b hb
  · by_cases e : x = v
    · subst e
      exact Or.inr (List.mem_append_left _ (List.mem_map.2 ⟨y, hy, rfl⟩))
    · have hx' : rf x ≠ none := by rwa [hset x e] at hx
      rcases h.pend x hx' y hy with ⟨h1, h2, h3⟩ | h1
      · left
        have hyv : y ≠ v := hne y h1
        refine ⟨by rw [hset y hyv]; exact h1, ?_, ?_⟩
        · intro hyV
          rw [hSx x e]; exact h2 hyV
        · rcases h3 with h3 | ⟨h3, h4⟩
          · exact Or.inl h3
          · refine Or.inr ⟨hsettle y hyv h3, fun w hw => ?_⟩
            rw [hSx y hyv] at hw
            rw [hSx x e]
            exact h4 w hw
      · exact Or.inr (List.mem_append_right _ h1)

theorem Inv.top_settled {r v : Fin n} {K : List (Fin n × Fin n)} {rf : RF n} (hac : NoCycle nb)
    (h : Inv nb V ((r, v) :: K) rf) : v = r ∨ settled K v := by
  by_cases e : v = r
  · exact Or.inl e
  · refine Or.inr (fun z hz => ?_)
    have hpw := (List.pairwise_cons.1 h.chain).1 (v, z) hz
    have hedge := (h.entries (r, v) List.mem_cons_self).2
    exact e (hac r v hedge hpw)

/-- A pushed entry that is already accounted for is dropped. -/
theorem Inv.skip {r v : Fin n} {K : List (Fin n × Fin n)} {rf : RF n} (h : Inv nb V ((r, v) :: K) rf)
    (hv : rf v ≠ none) (hs : v ∈ Sx rf r) : Inv nb V K rf := by
  have hsub : ∀ u, settled ((r, v) :: K) u → settled K u := fun u hu z hz => hu z (List.mem_cons_of_mem _ hz)
  have hrx : rf r ≠ none := (h.entries (r, v) List.mem_cons_self).1
  refine
  { sound := h.sound
    frozen := fun x hx u hu => ?_
    closed := h.closed
    entries := fun e he => h.entries e (List.mem_cons_of_mem _ he)
    chain := (List.pairwise_cons.1 h.chain).2
    pend := fun x hx y hy => ?_ }
  · rcases h.frozen x hx u hu with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, hsub u h2⟩
  · rcases h.pend x hx y hy with ⟨h1, h2, h3⟩ | h1
    · refine Or.inl ⟨h1, h2, ?_⟩
      rcases h3 with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      · exact Or.inr ⟨hsub y h3, h4⟩
    · rcases List.mem_cons.1 h1 with e | e
      · have ex : x = r := (Prod.mk.inj e).1
        have ey : y = v := (Prod.mk.inj e).2
        rw [ex, ey]
        refine Or.inl ⟨hv, fun _ => hs, ?_⟩
        by_cases e' : v = r
        · exact Or.inl e'
        · rcases h.frozen r hrx v hs with h1 | ⟨_, h2⟩
          · exact absurd h1 e'
          · exact Or.inr ⟨hsub v h2, h.closed r hrx v hs e'⟩
      · exact Or.inr e

/-- A pushed entry is absorbed: `reachFrom[r] |= {v if v in visited} | reachFrom[v]`. -/
theorem Inv.absorb {r v : Fin n} {K : List (Fin n × Fin n)} {rf : RF n} {Sv : VSet n} (hac : NoCycle nb)
    (h : Inv nb V ((r, v) :: K) rf) (hv : rf v = some Sv) (hs : v ∉ Sx rf r) :
    Inv nb V K (setRF rf r (some (absorbSet V (Sx rf r) v Sv))) := by
  have hrr : rf r ≠ none := (h.entries (r, v) List.mem_cons_self).1
  have hedge : v ∈ nb r := (h.entries (r, v) List.mem_cons_self).2
  have hsub : ∀ u, settled ((r, v) :: K) u → settled K u := fun u hu z hz => hu z (List.mem_cons_of_mem _ hz)
  have hrs : ¬ settled ((r, v) :: K) r := fun hh => hh v List.mem_cons_self
  have hvD : rf v ≠ none := by rw [hv]; simp
  have hSv : Sx rf v = Sv := by simp [Sx, hv]
  have hrSx : rf r = some (Sx rf r) := by
    obtain ⟨Sr, hSr⟩ := Option.ne_none_iff_exists'.1 hrr
    simp [Sx, hSr]
  have hset : ∀ x, rf x ≠ none → setRF rf r (some (absorbSet V (Sx rf r) v Sv)) x ≠ none := fun x hx => by
    by_cases e : x = r
    · rw [e, setRF_same]; simp
    · rw [setRF_ne _ _ e]; exact hx
  have hset' : ∀ x, setRF rf r (some (absorbSet V (Sx rf r) v Sv)) x ≠ none → rf x ≠ none := fun x hx => by
    by_cases e : x = r
    · rw [e]; exact hrr
    · rwa [setRF_ne _ _ e] at hx
  have hSxne : ∀ x, x ≠ r → Sx (setRF rf r (some (absorbSet V (Sx rf r) v Sv))) x = Sx rf x :=
    fun x hx => Sx_setRF_ne rf _ hx
  have hSxr : Sx (setRF rf r (some (absorbSet V (Sx rf r) v Sv))) r = absorbSet V (Sx rf r) v Sv :=
    Sx_setRF_same rf r _
  have hSr_le : ∀ u, u ∈ Sx rf r → u ∈ absorbSet V (Sx rf r) v Sv := fun u hu =>
    mem_absorbSet.2 (Or.inl (Or.inl hu))
  have hSv_le : ∀ u, u ∈ Sv → u ∈ absorbSet V (Sx rf r) v Sv := fun u hu => mem_absorbSet.2 (Or.inr hu)
  have hnotr : ∀ x, rf x ≠ none → ∀ u, u ∈ Sx rf x → u ≠ x → u ≠ r := by
    intro x hx u hu hux e
    rcases h.frozen x hx u hu with h1 | ⟨_, h2⟩
    · exact hux h1
    · exact hrs (e ▸ h2)
  have hvcase : v = r ∨ settled K v := h.top_settled hac
  refine
  { sound := fun x S hx u hu => ?_
    frozen := fun x hx u hu => ?_
    closed := fun x hx u hu hux w hw => ?_
    entries := fun e he => ?_
    chain := (List.pairwise_cons.1 h.chain).2
    pend := fun x hx y hy => ?_ }
  · by_cases ex : x = r
    · rw [ex, setRF_same] at hx
      have hSS := Option.some.inj hx
      rw [← hSS] at hu
      rw [ex]
      rcases mem_absorbSet.1 hu with (h1 | h1) | h1
      · exact h.sound r (Sx rf r) hrSx u h1
      · obtain ⟨e1, e2⟩ := h1
        rw [e1]
        exact ⟨e2, Digraph.Reaches.edge ((cg_edge nb r v).2 hedge)⟩
      · obtain ⟨hV', hr'⟩ := h.sound v Sv hv u h1
        exact ⟨hV', Digraph.Reaches.head ((cg_edge nb r v).2 hedge) hr'⟩
    · rw [setRF_ne _ _ ex] at hx
      exact h.sound x S hx u hu
  · have hx' := hset' x hx
    by_cases ex : x = r
    · rw [ex, hSxr] at hu
      have hfromv : u = v → (u = x ∨ (setRF rf r (some (absorbSet V (Sx rf r) v Sv)) u ≠ none ∧ settled K u)) := by
        intro e1
        rcases hvcase with e2 | e2
        · exact Or.inl (by rw [ex, e1, e2])
        · exact Or.inr ⟨hset u (by rw [e1]; exact hvD), by rw [e1]; exact e2⟩
      rcases mem_absorbSet.1 hu with (h1 | h1) | h1
      · rcases h.frozen r hrr u h1 with h2 | ⟨h2, h3⟩
        · exact Or.inl (by rw [ex]; exact h2)
        · exact Or.inr ⟨hset u h2, hsub u h3⟩
      · exact hfromv h1.1
      · rcases h.frozen v hvD u (by rw [hSv]; exact h1) with h2 | ⟨h2, h3⟩
        · exact hfromv h2
        · exact Or.inr ⟨hset u h2, hsub u h3⟩
    · rw [hSxne x ex] at hu
      rcases h.frozen x hx' u hu with h2 | ⟨h2, h3⟩
      · exact Or.inl h2
      · exact Or.inr ⟨hset u h2, hsub u h3⟩
  · have hx' := hset' x hx
    by_cases ex : x = r
    · rw [ex] at hu hux ⊢
      rw [hSxr] at hu ⊢
      rw [hSxne u hux] at hw
      rcases mem_absorbSet.1 hu with (h1 | h1) | h1
      · exact hSr_le w (h.closed r hrr u h1 hux w hw)
      · obtain ⟨e1, _⟩ := h1
        rw [e1, hSv] at hw
        exact hSv_le w hw
      · by_cases euv : u = v
        · rw [euv, hSv] at hw
          exact hSv_le w hw
        · have := h.closed v hvD u (by rw [hSv]; exact h1) euv w hw
          rw [hSv] at this
          exact hSv_le w this
    · rw [hSxne x ex] at hu ⊢
      have hur : u ≠ r := hnotr x hx' u hu hux
      rw [hSxne u hur] at hw
      exact h.closed x hx' u hu hux w hw
  · obtain ⟨h1, h2⟩ := h.entries e (List.mem_cons_of_mem _ he)
    exact ⟨hset e.1 h1, h2⟩
  · have hx' := hset' x hx
    have hSxr_le : ∀ u, u ∈ Sx rf x → u ∈ Sx (setRF rf r (some (absorbSet V (Sx rf r) v Sv))) x := by
      intro u hu
      by_cases ex : x = r
      · rw [ex, hSxr]
        rw [ex] at hu
        exact hSr_le u hu
      · rw [hSxne x ex]
        exact hu
    rcases h.pend x hx' y hy with ⟨h1, h2, h3⟩ | h1
    · left
      refine ⟨hset y h1, fun hyV => hSxr_le y (h2 hyV), ?_⟩
      rcases h3 with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      · have hyr : y ≠ r := fun e => hrs (e ▸ h3)
        refine Or.inr ⟨hsub y h3, fun w hw => hSxr_le w (h4 w ?_)⟩
        rw [hSxne y hyr] at hw
        exact hw
    · rcases List.mem_cons.1 h1 with e | e
      · have ex : x = r := (Prod.mk.inj e).1
        have ey : y = v := (Prod.mk.inj e).2
        rw [ex, ey]
        left
        refine ⟨hset v hvD, fun hV => ?_, ?_⟩
        · rw [hSxr]
          exact mem_absorbSet.2 (Or.inl (Or.inr ⟨rfl, hV⟩))
        · by_cases evr : v = r
          · exact Or.inl evr
          · refine Or.inr ⟨hvcase.resolve_left evr, fun w hw => ?_⟩
            rw [hSxne v evr, hSv] at hw
            rw [hSxr]
            exact hSv_le w hw
      · exact Or.inr e

/-- One step of the machine preserves the invariant. -/
theorem Inv.step {c c' : Cfg n} (hac : NoCycle nb) (h : Inv nb V c.stack c.rf) (hs : MemoDFS.step nb V c = some c') :
    Inv nb V c'.stack c'.rf := by
  rcases c with ⟨stack, rf⟩
  cases stack with
  | nil => simp [MemoDFS.step] at hs
  | cons e K =>
    obtain ⟨r, v⟩ := e
    have hedge : (cg nb).Edge r v := (cg_edge nb r v).2 (h.entries (r, v) List.mem_cons_self).2
    cases hv : rf v with
    | none =>
      simp only [MemoDFS.step, hv] at hs
      cases hs
      refine Inv.alloc (S0 := (r, v) :: K) h hv ?_
      intro e he
      rcases List.mem_cons.1 he with e' | e'
      · rw [e']
        exact Or.inr (Digraph.Reaches.edge hedge)
      · have h1 := (List.pairwise_cons.1 h.chain).1 e e'
        exact Digraph.ReachesRefl.trans h1 (Or.inr (Digraph.Reaches.edge hedge))
    | some Sv =>
      simp only [MemoDFS.step, hv] at hs
      by_cases hmem : v ∈ Sx rf r
      · rw [if_pos hmem] at hs
        cases hs
        exact Inv.skip h (by show rf v ≠ none; rw [hv]; simp) hmem
      · rw [if_neg hmem] at hs
        cases hs
        exact Inv.absorb hac h hv hmem

theorem MS.inv {c c' : Cfg n} (hac : NoCycle nb) (h : Inv nb V c.stack c.rf) (hm : MS nb V c c') :
    Inv nb V c'.stack c'.rf := by
  induction hm with
  | refl => exact h
  | step hs _ ih => exact ih (Inv.step hac h hs)

end inv

section run

variable {nb : Fin n → List (Fin n)} {V : VSet n}

theorem setRF_some_ne (rf : RF n) (r : Fin n) (S : VSet n) {x : Fin n} (hx : rf x ≠ none) :
    setRF rf r (some S) x ≠ none := by
  by_cases e : x = r
  · rw [e, setRF_same]; simp
  · rw [setRF_ne _ _ e]; exact hx

theorem step_mono {c c' : Cfg n} (hs : MemoDFS.step nb V c = some c') {x : Fin n} (hx : c.rf x ≠ none) :
    c'.rf x ≠ none := by
  rcases c with ⟨stack, rf⟩
  cases stack with
  | nil => simp [MemoDFS.step] at hs
  | cons e K =>
    obtain ⟨r, v⟩ := e
    cases hv : rf v with
    | none =>
      simp only [MemoDFS.step, hv] at hs
      cases hs
      exact setRF_some_ne rf v ∅ hx
    | some Sv =>
      simp only [MemoDFS.step, hv] at hs
      by_cases hm : v ∈ Sx rf r
      · rw [if_pos hm] at hs
        cases hs
        exact hx
      · rw [if_neg hm] at hs
        cases hs
        exact setRF_some_ne rf r _ hx

theorem MS.mono {c c' : Cfg n} (hm : MS nb V c c') {x : Fin n} (hx : c.rf x ≠ none) : c'.rf x ≠ none := by
  induction hm with
  | refl => exact hx
  | step hs _ ih => exact ih (step_mono hs hx)

/-! ### Termination (no hypothesis on `nb`) -/

/-- The number of vertices not yet in the dict. -/
@[expose] noncomputable def U (rf : RF n) : Nat := VSet.card (VSet.ofPred fun x => rf x = none)

theorem U_le {rf rf' : RF n} (h : ∀ x, rf x ≠ none → rf' x ≠ none) : U rf' ≤ U rf := by
  refine VSet.card_mono (fun x hx => ?_)
  have hx' : rf' x = none := hx
  show rf x = none
  exact Classical.byContradiction fun hn => h x hn hx'

theorem U_lt_alloc {rf : RF n} {v : Fin n} (hv : rf v = none) : U (setRF rf v (some ∅)) < U rf := by
  refine VSet.card_lt_of_ssubset (v := v) (fun x hx => ?_) (show v ∈ VSet.ofPred (fun x => rf x = none) from hv)
    (fun hh => ?_)
  · have hx' : setRF rf v (some ∅) x = none := hx
    show rf x = none
    exact Classical.byContradiction fun hn => setRF_some_ne rf v ∅ hn hx'
  · have : setRF rf v (some ∅) v = none := hh
    rw [setRF_same] at this
    exact absurd this (by simp)

theorem step_total (nb : Fin n → List (Fin n)) (V : VSet n) (e : Fin n × Fin n) (K : List (Fin n × Fin n))
    (rf : RF n) : ∃ c', MemoDFS.step nb V ⟨e :: K, rf⟩ = some c' := by
  obtain ⟨r, v⟩ := e
  cases hv : rf v with
  | none =>
    exact ⟨⟨(nb v).map (fun z => (v, z)) ++ (r, v) :: K, setRF rf v (some ∅)⟩, by simp only [MemoDFS.step, hv]⟩
  | some Sv =>
    by_cases hm : v ∈ Sx rf r
    · exact ⟨⟨K, rf⟩, by simp only [MemoDFS.step, hv, if_pos hm]⟩
    · exact ⟨⟨K, setRF rf r (some (absorbSet V (Sx rf r) v Sv))⟩, by simp only [MemoDFS.step, hv, if_neg hm]⟩

theorem step_meas {r v : Fin n} {K : List (Fin n × Fin n)} {rf : RF n} {c' : Cfg n}
    (hs : MemoDFS.step nb V ⟨(r, v) :: K, rf⟩ = some c') :
    U c'.rf < U rf ∨ (U c'.rf ≤ U rf ∧ c'.stack.length < K.length + 1) := by
  cases hv : rf v with
  | none =>
    simp only [MemoDFS.step, hv] at hs
    cases hs
    exact Or.inl (U_lt_alloc hv)
  | some Sv =>
    simp only [MemoDFS.step, hv] at hs
    by_cases hm : v ∈ Sx rf r
    · rw [if_pos hm] at hs
      cases hs
      exact Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    · rw [if_neg hm] at hs
      cases hs
      exact Or.inr ⟨U_le (fun x hx => setRF_some_ne rf r _ hx), Nat.lt_succ_self _⟩

/-- The machine halts from every configuration. -/
theorem halts (nb : Fin n → List (Fin n)) (V : VSet n) :
    ∀ (u k : Nat) (c : Cfg n), U c.rf = u → c.stack.length = k → ∃ rf', MS nb V c ⟨[], rf'⟩ := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ihu =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k ihk =>
      intro c hu hk
      rcases c with ⟨stack, rf⟩
      cases stack with
      | nil => exact ⟨rf, MS.refl _⟩
      | cons e K =>
        obtain ⟨r, v⟩ := e
        have hu' : U rf = u := hu
        have hk' : K.length + 1 = k := hk
        obtain ⟨c', hs⟩ := step_total nb V (r, v) K rf
        rcases step_meas hs with hlt | ⟨hle, hlen⟩
        · obtain ⟨rf', h⟩ := ihu (U c'.rf) (hu' ▸ hlt) c'.stack.length c' rfl rfl
          exact ⟨rf', MS.step hs h⟩
        · rcases Nat.lt_or_ge (U c'.rf) u with hl | hge
          · obtain ⟨rf', h⟩ := ihu (U c'.rf) hl c'.stack.length c' rfl rfl
            exact ⟨rf', MS.step hs h⟩
          · have heq : U c'.rf = u := Nat.le_antisymm (hu' ▸ hle) hge
            obtain ⟨rf', h⟩ := ihk c'.stack.length (hk' ▸ hlen) c' heq rfl
            exact ⟨rf', MS.step hs h⟩

/-! ### The result -/

theorem Inv.init : Inv nb V [] (fun _ => none) where
  sound := fun x S hx => by simp at hx
  frozen := fun x hx => absurd rfl hx
  closed := fun x hx => absurd rfl hx
  entries := fun e he => by simp at he
  chain := List.Pairwise.nil
  pend := fun x hx => absurd rfl hx

/-- A quiescent state (empty stack) holds the exact answer: `reachFrom[x]` is the set of visited vertices reachable from `x`
in at least one step. -/
theorem Inv.final {rf : RF n} (h : Inv nb V [] rf) {x : Fin n} (hx : rf x ≠ none) (u : Fin n) :
    u ∈ Sx rf x ↔ u ∈ V ∧ (cg nb).Reaches x u := by
  constructor
  · intro hu
    obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hx
    have : Sx rf x = S := by simp [Sx, hS]
    rw [this] at hu
    exact h.sound x S hS u hu
  · rintro ⟨hV, p⟩
    have key : ∀ y, (cg nb).Reaches x y → rf y ≠ none ∧ ∀ w, w ∈ Sx rf y → w ∈ Sx rf x := by
      intro y p'
      induction p' with
      | edge e =>
        rcases h.pend x hx _ ((cg_edge nb _ _).1 e) with ⟨h1, _, h3⟩ | h1
        · refine ⟨h1, ?_⟩
          rcases h3 with h3 | ⟨_, h4⟩
          · rw [h3]; exact fun w hw => hw
          · exact h4
        · simp at h1
      | tail p'' e ih =>
        rcases h.pend _ ih.1 _ ((cg_edge nb _ _).1 e) with ⟨h1, _, h3⟩ | h1
        · refine ⟨h1, fun w hw => ih.2 w ?_⟩
          rcases h3 with h3 | ⟨_, h4⟩
          · rw [h3] at hw; exact hw
          · exact h4 w hw
        · simp at h1
    cases p with
    | edge e =>
      rcases h.pend x hx _ ((cg_edge nb _ _).1 e) with ⟨_, h2, _⟩ | h1
      · exact h2 hV
      · simp at h1
    | tail p' e =>
      rename_i y
      obtain ⟨hy, hsub⟩ := key y p'
      rcases h.pend y hy _ ((cg_edge nb _ _).1 e) with ⟨_, h2, _⟩ | h1
      · exact hsub u (h2 hV)
      · simp at h1

theorem Run.inv (hac : NoCycle nb) {rs : List (Fin n)} {rf rf' : RF n} (hr : Run nb V rs rf rf') (hI : Inv nb V [] rf) :
    Inv nb V [] rf' ∧ (∀ x, rf x ≠ none → rf' x ≠ none) ∧ (∀ r, r ∈ rs → rf' r ≠ none) := by
  induction hr with
  | nil => exact ⟨hI, fun _ h => h, fun r hr => by simp at hr⟩
  | @skip r rs rf rf' hr0 _ ih =>
    obtain ⟨a, b, c⟩ := ih hI
    refine ⟨a, b, fun r' hr' => ?_⟩
    rcases List.mem_cons.1 hr' with e | e
    · rw [e]; exact b r hr0
    · exact c r' e
  | @go r rs rf rf1 rf' hr0 hm _ ih =>
    have start : Inv nb V ((nb r).map (fun z => (r, z))) (setRF rf r (some ∅)) := by
      have := Inv.alloc (S0 := []) hI hr0 (fun e he => by simp at he)
      simpa using this
    have hI1 : Inv nb V [] rf1 := MS.inv hac start hm
    have hmono : ∀ x, rf x ≠ none → rf1 x ≠ none := fun x hx =>
      MS.mono hm (show setRF rf r (some ∅) x ≠ none from setRF_some_ne rf r ∅ hx)
    have hr1 : rf1 r ≠ none := MS.mono hm (show setRF rf r (some ∅) r ≠ none by rw [setRF_same]; simp)
    obtain ⟨a, b, c⟩ := ih hI1
    refine ⟨a, fun x hx => b x (hmono x hx), fun r' hr' => ?_⟩
    rcases List.mem_cons.1 hr' with e | e
    · rw [e]; exact b r hr1
    · exact c r' e

theorem run_exists (hac : NoCycle nb) :
    ∀ (rs : List (Fin n)) (rf : RF n), Inv nb V [] rf → ∃ rf', Run nb V rs rf rf'
  | [], rf, _ => ⟨rf, Run.nil⟩
  | r :: rs, rf, hI => by
    by_cases hr : rf r = none
    · obtain ⟨rf1, hm⟩ := halts nb V _ _ (⟨(nb r).map (fun z => (r, z)), setRF rf r (some ∅)⟩ : Cfg n) rfl rfl
      have start : Inv nb V ((nb r).map (fun z => (r, z))) (setRF rf r (some ∅)) := by
        have := Inv.alloc (S0 := []) hI hr (fun e he => by simp at he)
        simpa using this
      obtain ⟨rf', h'⟩ := run_exists hac rs rf1 (MS.inv hac start hm)
      exact ⟨rf', Run.go hr hm h'⟩
    · obtain ⟨rf', h'⟩ := run_exists hac rs rf hI
      exact ⟨rf', Run.skip hr h'⟩

/-- **Specification of the memoised search.** On a neighbour function without cycles through two distinct vertices, the loop
`for r in reachset` halts and gives each `r` in the list exactly the visited vertices reachable from `r` in `>= 1` steps. -/
theorem run_spec (hac : NoCycle nb) {rs : List (Fin n)} {rf' : RF n} (h : Run nb V rs (fun _ => none) rf') :
    ∀ r, r ∈ rs → rf' r ≠ none ∧ ∀ u, u ∈ Sx rf' r ↔ u ∈ V ∧ (cg nb).Reaches r u := by
  obtain ⟨hI, _, hrs⟩ := Run.inv hac h Inv.init
  exact fun r hr => ⟨hrs r hr, hI.final (hrs r hr)⟩

end run

end MemoDFS

end

end SccReach
