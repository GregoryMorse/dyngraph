module

public import SccReach.Basic.SCC

/-! X08: the two worklist loops of the released deletion as machines over an abstract successor-list function.

* `visited` (the `while len(allpreds) != 0` loop):
  ```
  while len(allpreds) != 0:
    v = allpreds.pop()
    visited.add(v)
    for z in up(v):
      if not z in visited: allpreds.add(z)
  ```
  `Step.pop` pops any member of the set `allpreds` (`set.pop` picks an arbitrary element), `Star` is the reflexive-transitive
  closure; a halting run ends with `allpreds = {}` and `visited` is the closure of the seeds under `up` (`visited_spec`);

* `check_reach`:
  ```
  visited, stack = set(), {v}
  while len(stack) != 0:
    v = stack.pop()
    if v == target: return True
    for w in pred[v]:
      if w != v and not w in visited and w in region: stack.add(w); visited.add(w)
  return False
  ```
  `CR` is its big-step semantics; the answer is `True` iff `target` is explored (`checkReach_spec`). -/

namespace SccReach

public section

namespace WL

open Classical

variable {n : Nat}

/-! ### The `visited` loop -/

/-- `(allpreds, visited)`. -/
structure St (n : Nat) where
  W : VSet n
  Vis : VSet n

/-- The vertices added to `allpreds` when `v` is processed. -/
@[expose] def newV (up : Fin n → List (Fin n)) (Vis : VSet n) (v : Fin n) : VSet n :=
  VSet.ofPred fun z => z ∈ up v ∧ z ∉ Vis ∧ z ≠ v

/-- One iteration of the `while` loop; `up v` lists the vertices considered for `v`. -/
inductive Step (up : Fin n → List (Fin n)) : St n → St n → Prop
  | pop {W Vis : VSet n} {v : Fin n} : v ∈ W → Step up ⟨W, Vis⟩ ⟨(W \ {v}) ∪ newV up Vis v, Vis ∪ {v}⟩

inductive Star (up : Fin n → List (Fin n)) : St n → St n → Prop
  | refl (s : St n) : Star up s s
  | step {s s' s'' : St n} : Step up s s' → Star up s' s'' → Star up s s''

/-- The least set containing the seeds and closed under `up`. -/
inductive Clo (up : Fin n → List (Fin n)) (seeds : VSet n) : Fin n → Prop
  | seed {v : Fin n} : v ∈ seeds → Clo up seeds v
  | up {v z : Fin n} : Clo up seeds v → z ∈ up v → Clo up seeds z

theorem mem_W' {up : Fin n → List (Fin n)} {W Vis : VSet n} {v x : Fin n} :
    x ∈ (W \ {v}) ∪ newV up Vis v ↔ (x ∈ W ∧ x ≠ v) ∨ (x ∈ up v ∧ x ∉ Vis ∧ x ≠ v) := by
  simp only [VSet.mem_union, VSet.mem_sdiff, VSet.mem_singleton, newV, VSet.mem_ofPred]

theorem mem_Vis' {Vis : VSet n} {v x : Fin n} : x ∈ Vis ∪ {v} ↔ x ∈ Vis ∨ x = v := by
  simp only [VSet.mem_union, VSet.mem_singleton]

/-- The invariant of the loop. -/
structure VInv (up : Fin n → List (Fin n)) (seeds : VSet n) (s : St n) : Prop where
  disj : ∀ x, x ∈ s.W → x ∉ s.Vis
  seeded : ∀ x, x ∈ seeds → x ∈ s.W ∨ x ∈ s.Vis
  sound : ∀ x, (x ∈ s.W ∨ x ∈ s.Vis) → Clo up seeds x
  closed : ∀ y, y ∈ s.Vis → ∀ z, z ∈ up y → z ∈ s.W ∨ z ∈ s.Vis

theorem VInv.init (up : Fin n → List (Fin n)) (seeds : VSet n) : VInv up seeds ⟨seeds, ∅⟩ where
  disj := fun x _ hx => hx
  seeded := fun x hx => Or.inl hx
  sound := fun x hx => by
    rcases hx with hx | hx
    · exact Clo.seed hx
    · exact absurd hx (by simp)
  closed := fun y hy => absurd hy (by simp)

theorem VInv.step {up : Fin n → List (Fin n)} {seeds : VSet n} {s s' : St n} (h : VInv up seeds s) (hs : Step up s s') :
    VInv up seeds s' := by
  cases hs with
  | @pop W Vis v hv =>
    have hvn : v ∉ Vis := h.disj v hv
    refine
    { disj := fun x hx hx' => ?_
      seeded := fun x hx => ?_
      sound := fun x hx => ?_
      closed := fun y hy z hz => ?_ }
    · rcases mem_W'.1 hx with hx | hx
      · rcases mem_Vis'.1 hx' with h1 | h1
        · exact h.disj x hx.1 h1
        · exact hx.2 h1
      · rcases mem_Vis'.1 hx' with h1 | h1
        · exact hx.2.1 h1
        · exact hx.2.2 h1
    · rcases h.seeded x hx with h1 | h1
      · by_cases e : x = v
        · exact Or.inr (mem_Vis'.2 (Or.inr e))
        · exact Or.inl (mem_W'.2 (Or.inl ⟨h1, e⟩))
      · exact Or.inr (mem_Vis'.2 (Or.inl h1))
    · rcases hx with hx | hx
      · rcases mem_W'.1 hx with hx | hx
        · exact h.sound x (Or.inl hx.1)
        · exact Clo.up (h.sound v (Or.inl hv)) hx.1
      · rcases mem_Vis'.1 hx with hx | hx
        · exact h.sound x (Or.inr hx)
        · rw [hx]; exact h.sound v (Or.inl hv)
    · rcases mem_Vis'.1 hy with hy | hy
      · rcases h.closed y hy z hz with h1 | h1
        · by_cases e : z = v
          · exact Or.inr (mem_Vis'.2 (Or.inr e))
          · exact Or.inl (mem_W'.2 (Or.inl ⟨h1, e⟩))
        · exact Or.inr (mem_Vis'.2 (Or.inl h1))
      · rw [hy] at hz
        by_cases h1 : z ∈ Vis
        · exact Or.inr (mem_Vis'.2 (Or.inl h1))
        · by_cases e : z = v
          · exact Or.inr (mem_Vis'.2 (Or.inr e))
          · exact Or.inl (mem_W'.2 (Or.inr ⟨hz, h1, e⟩))

theorem Star.inv {up : Fin n → List (Fin n)} {seeds : VSet n} {s s' : St n} (h : VInv up seeds s) (hm : Star up s s') :
    VInv up seeds s' := by
  induction hm with
  | refl => exact h
  | step hs _ ih => exact ih (h.step hs)

/-- The loop halts. -/
theorem visited_halts (up : Fin n → List (Fin n)) (seeds : VSet n) :
    ∀ (m : Nat) (s : St n), VSet.card (VSet.ofPred fun x => x ∉ s.Vis) = m → VInv up seeds s →
      ∃ Vis, Star up s ⟨∅, Vis⟩ := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro s hm hI
    by_cases hW : ∀ x, x ∉ s.W
    · refine ⟨s.Vis, ?_⟩
      have : s = ⟨∅, s.Vis⟩ := by
        cases s with
        | mk W Vis =>
          have : W = ∅ := VSet.ext (fun x => ⟨fun h => absurd h (hW x), fun h => absurd h (by simp)⟩)
          simp [this]
      rw [this]
      exact Star.refl _
    · obtain ⟨v, hv⟩ : ∃ v, v ∈ s.W := Classical.byContradiction fun hn => hW (fun x hx => hn ⟨x, hx⟩)
      have hvn : v ∉ s.Vis := hI.disj v hv
      obtain ⟨W, Vis⟩ := s
      have hstep := Step.pop (up := up) (W := W) (Vis := Vis) (v := v) hv
      have hlt : VSet.card (VSet.ofPred fun x => x ∉ (Vis ∪ {v} : VSet n)) < m := by
        rw [← hm]
        refine VSet.card_lt_of_ssubset (v := v) (fun x hx => ?_) (show v ∈ VSet.ofPred (fun x => x ∉ Vis) from hvn)
          (fun hh => ?_)
        · have hx' : x ∉ (Vis ∪ {v} : VSet n) := hx
          show x ∉ Vis
          exact fun h' => hx' (mem_Vis'.2 (Or.inl h'))
        · have hh' : v ∉ (Vis ∪ {v} : VSet n) := hh
          exact hh' (mem_Vis'.2 (Or.inr rfl))
      obtain ⟨Vis', h'⟩ := ih _ hlt _ rfl (hI.step hstep)
      exact ⟨Vis', Star.step hstep h'⟩

/-- **Specification of the `visited` loop**: a halting run gives the closure of the seeds under `up`. -/
theorem visited_spec {up : Fin n → List (Fin n)} {seeds : VSet n} {Vis : VSet n}
    (h : Star up ⟨seeds, ∅⟩ ⟨∅, Vis⟩) (x : Fin n) : x ∈ Vis ↔ Clo up seeds x := by
  have hI := Star.inv (VInv.init up seeds) h
  constructor
  · intro hx
    exact hI.sound x (Or.inr hx)
  · intro hx
    induction hx with
    | seed hs =>
      rcases hI.seeded _ hs with h1 | h1
      · exact absurd h1 (by simp)
      · exact h1
    | up _ hz ih =>
      rcases hI.closed _ ih _ hz with h1 | h1
      · exact absurd h1 (by simp)
      · exact h1

/-! ### `check_reach` -/

/-- The vertices pushed when `v` is expanded. -/
@[expose] def newC (pred : Fin n → List (Fin n)) (R Vd : VSet n) (v : Fin n) : VSet n :=
  VSet.ofPred fun w => w ∈ pred v ∧ w ≠ v ∧ w ∉ Vd ∧ w ∈ R

/-- Big-step semantics of the `while` loop on `(stack, visited)`; `pred v` lists the predecessors of `v`, `R` is `w in sccs[xcomp]`. -/
inductive CR (pred : Fin n → List (Fin n)) (R : VSet n) (target : Fin n) : VSet n → VSet n → Bool → Prop
  | found {S Vd : VSet n} {v : Fin n} : v ∈ S → v = target → CR pred R target S Vd true
  | cont {S Vd : VSet n} {v : Fin n} {b : Bool} : v ∈ S → v ≠ target →
      CR pred R target ((S \ {v}) ∪ newC pred R Vd v) (Vd ∪ newC pred R Vd v) b → CR pred R target S Vd b
  | empty {S Vd : VSet n} : (∀ x, x ∉ S) → CR pred R target S Vd false

/-- The vertices that the search explores: `y`, and the members of `R` that lead to an explored vertex by an edge. -/
inductive Exp (pred : Fin n → List (Fin n)) (R : VSet n) (y : Fin n) : Fin n → Prop
  | start : Exp pred R y y
  | step {u w : Fin n} : Exp pred R y u → w ∈ pred u → w ≠ u → w ∈ R → Exp pred R y w

theorem mem_S' {pred : Fin n → List (Fin n)} {R S Vd : VSet n} {v x : Fin n} :
    x ∈ (S \ {v}) ∪ newC pred R Vd v ↔ (x ∈ S ∧ x ≠ v) ∨ (x ∈ pred v ∧ x ≠ v ∧ x ∉ Vd ∧ x ∈ R) := by
  simp only [VSet.mem_union, VSet.mem_sdiff, VSet.mem_singleton, newC, VSet.mem_ofPred]

theorem mem_Vd' {pred : Fin n → List (Fin n)} {R Vd : VSet n} {v x : Fin n} :
    x ∈ Vd ∪ newC pred R Vd v ↔ x ∈ Vd ∨ (x ∈ pred v ∧ x ≠ v ∧ x ∉ Vd ∧ x ∈ R) := by
  simp only [VSet.mem_union, newC, VSet.mem_ofPred]

/-- The invariant of `check_reach`. -/
structure CInv (pred : Fin n → List (Fin n)) (R : VSet n) (y target : Fin n) (S Vd : VSet n) : Prop where
  sound : ∀ x, (x ∈ S ∨ x ∈ Vd) → Exp pred R y x
  closed : ∀ u, (u = y ∨ u ∈ Vd) → u ∉ S → ∀ w, w ∈ pred u → w ≠ u → w ∈ R → w ∈ Vd
  tgt : (target = y ∨ target ∈ Vd) → target ∈ S

theorem CInv.init (pred : Fin n → List (Fin n)) (R : VSet n) (y target : Fin n) :
    CInv pred R y target {y} ∅ where
  sound := fun x hx => by
    rcases hx with hx | hx
    · have : x = y := hx
      rw [this]; exact Exp.start
    · exact absurd hx (by simp)
  closed := fun u hu hus => by
    rcases hu with hu | hu
    · exact absurd (show u ∈ ({y} : VSet n) from hu) hus
    · exact absurd hu (by simp)
  tgt := fun h => by
    rcases h with h | h
    · exact (show target ∈ ({y} : VSet n) from h)
    · exact absurd h (by simp)

theorem CInv.cont {pred : Fin n → List (Fin n)} {R : VSet n} {y target : Fin n} {S Vd : VSet n} {v : Fin n}
    (h : CInv pred R y target S Vd) (hv : v ∈ S) (hvt : v ≠ target) :
    CInv pred R y target ((S \ {v}) ∪ newC pred R Vd v) (Vd ∪ newC pred R Vd v) := by
  have hexp : Exp pred R y v := h.sound v (Or.inl hv)
  refine
  { sound := fun x hx => ?_
    closed := fun u hu hus w hw hwu hwR => ?_
    tgt := fun ht => ?_ }
  · have hx' : x ∈ S ∨ x ∈ Vd ∨ (x ∈ pred v ∧ x ≠ v ∧ x ∉ Vd ∧ x ∈ R) := by
      rcases hx with hx | hx
      · rcases mem_S'.1 hx with hx | hx
        · exact Or.inl hx.1
        · exact Or.inr (Or.inr hx)
      · rcases mem_Vd'.1 hx with hx | hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr hx)
    rcases hx' with hn | hn | hn
    · exact h.sound x (Or.inl hn)
    · exact h.sound x (Or.inr hn)
    · exact Exp.step hexp hn.1 hn.2.1 hn.2.2.2
  · have hnS : u ∉ S ∨ u = v := by
      by_cases e : u = v
      · exact Or.inr e
      · exact Or.inl (fun hh => hus (mem_S'.2 (Or.inl ⟨hh, e⟩)))
    have hu' : u = y ∨ u ∈ Vd := by
      rcases hu with hu | hu
      · exact Or.inl hu
      · rcases mem_Vd'.1 hu with hu | hu
        · exact Or.inr hu
        · exact absurd (mem_S'.2 (Or.inr hu)) hus
    by_cases hwVd : w ∈ Vd
    · exact mem_Vd'.2 (Or.inl hwVd)
    · rcases hnS with hnS | e
      · exact mem_Vd'.2 (Or.inl (h.closed u hu' hnS w hw hwu hwR))
      · rw [e] at hw hwu
        exact mem_Vd'.2 (Or.inr ⟨hw, hwu, hwVd, hwR⟩)
  · have hn : target = y ∨ target ∈ Vd ∨ (target ∈ pred v ∧ target ≠ v ∧ target ∉ Vd ∧ target ∈ R) := by
      rcases ht with ht | ht
      · exact Or.inl ht
      · rcases mem_Vd'.1 ht with ht | ht
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr ht)
    rcases hn with hn | hn | hn
    · exact mem_S'.2 (Or.inl ⟨h.tgt (Or.inl hn), fun e => hvt e.symm⟩)
    · exact mem_S'.2 (Or.inl ⟨h.tgt (Or.inr hn), fun e => hvt e.symm⟩)
    · exact mem_S'.2 (Or.inr hn)

/-- **Specification of `check_reach`**: it answers `True` iff the target is explored. -/
theorem checkReach_spec {pred : Fin n → List (Fin n)} {R : VSet n} {y target : Fin n} {b : Bool}
    (h : CR pred R target {y} ∅ b) : b = true ↔ Exp pred R y target := by
  have key : ∀ {S Vd : VSet n} {b : Bool}, CR pred R target S Vd b → CInv pred R y target S Vd →
      (b = true ↔ Exp pred R y target) := by
    intro S Vd b hcr
    induction hcr with
    | found hv ht =>
      intro hI
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      rw [← ht]; exact hI.sound _ (Or.inl hv)
    | cont hv ht _ ih =>
      intro hI
      exact ih (hI.cont hv ht)
    | @empty S1 Vd1 hS =>
      intro hI
      refine ⟨fun h' => by simp at h', fun he => ?_⟩
      -- the target is explored, hence queued once: impossible with an empty stack
      exfalso
      have hin : target = y ∨ target ∈ Vd1 := by
        have : ∀ x, Exp pred R y x → x = y ∨ x ∈ Vd1 := by
          intro x hx
          induction hx with
          | start => exact Or.inl rfl
          | step hu hw hne hR ih =>
            exact Or.inr (hI.closed _ ih (hS _) _ hw hne hR)
        exact this _ he
      exact hS _ (hI.tgt hin)
  exact key h (CInv.init pred R y target)

/-- `check_reach` halts from every state (measure: unvisited vertices, then the stack size). -/
theorem checkReach_halts (pred : Fin n → List (Fin n)) (R : VSet n) (target : Fin n) :
    ∀ (u k : Nat) (S Vd : VSet n), VSet.card (VSet.ofPred fun x => x ∉ Vd) = u → VSet.card S = k →
      ∃ b, CR pred R target S Vd b := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ihu =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k ihk =>
      intro S Vd hu hk
      by_cases hemp : ∀ x, x ∉ S
      · exact ⟨false, CR.empty hemp⟩
      · obtain ⟨v, hv⟩ : ∃ v, v ∈ S := Classical.byContradiction fun hn => hemp (fun x hx => hn ⟨x, hx⟩)
        by_cases ht : v = target
        · exact ⟨true, CR.found hv ht⟩
        · by_cases hne : ∃ w, w ∈ newC pred R Vd v
          · obtain ⟨w, hw⟩ := hne
            have hw' := (mem_Vd'.1 (show w ∈ Vd ∪ newC pred R Vd v from by
              simp only [VSet.mem_union]; exact Or.inr hw))
            have hwn : w ∉ Vd := by
              have : w ∈ pred v ∧ w ≠ v ∧ w ∉ Vd ∧ w ∈ R := by
                simpa only [newC, VSet.mem_ofPred] using hw
              exact this.2.2.1
            have hlt : VSet.card (VSet.ofPred fun x => x ∉ (Vd ∪ newC pred R Vd v : VSet n)) < u := by
              rw [← hu]
              refine VSet.card_lt_of_ssubset (v := w) (fun x hx => ?_) (show w ∈ VSet.ofPred (fun x => x ∉ Vd) from hwn)
                (fun hh => ?_)
              · have hx' : x ∉ (Vd ∪ newC pred R Vd v : VSet n) := hx
                show x ∉ Vd
                exact fun h' => hx' (by simp only [VSet.mem_union]; exact Or.inl h')
              · have hh' : w ∉ (Vd ∪ newC pred R Vd v : VSet n) := hh
                exact hh' (by simp only [VSet.mem_union]; exact Or.inr hw)
            obtain ⟨b, hb⟩ := ihu _ hlt _ _ _ rfl rfl
            exact ⟨b, CR.cont hv ht hb⟩
          · have hnone : ∀ x, x ∉ newC pred R Vd v := fun x hx => hne ⟨x, hx⟩
            have hVd : (Vd ∪ newC pred R Vd v : VSet n) = Vd :=
              VSet.ext (fun x => ⟨fun h => by
                simp only [VSet.mem_union] at h
                exact h.elim id (fun h' => absurd h' (hnone x)),
                fun h => by simp only [VSet.mem_union]; exact Or.inl h⟩)
            have hlt : VSet.card ((S \ {v}) ∪ newC pred R Vd v) < k := by
              rw [← hk]
              refine VSet.card_lt_of_ssubset (v := v) (fun x hx => ?_) hv (fun hh => ?_)
              · rcases mem_S'.1 hx with h' | h'
                · exact h'.1
                · exact absurd (show x ∈ newC pred R Vd v by
                    simp only [newC, VSet.mem_ofPred]; exact h') (hnone x)
              · rcases mem_S'.1 hh with h' | h'
                · exact h'.2 rfl
                · exact h'.2.1 rfl
            obtain ⟨b, hb⟩ := ihk _ hlt _ (Vd ∪ newC pred R Vd v) (by rw [hVd]; exact hu) rfl
            exact ⟨b, CR.cont hv ht hb⟩

end WL

end

end SccReach
