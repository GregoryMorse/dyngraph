module

public import SccReach.Proof.NuutilaPop

/-! X03: the merging loop of a component root.  `reach[v]` becomes `reach[v] | sccs[e] | reach[e]` over the popped entries
`e`; the skipping test `x in reach[v]` does not lose anything because the entries are closed under reachability. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

theorem absorb_form (v y : Fin n) (st : NSt n) :
    ∃ R, absorb v y st = { st with rch := R } ∧ (∀ u, u ≠ v → R u = st.rch u) ∧
      (∀ t, st.rch v t = true → R v t = true) ∧
      (∀ t, R v t = true → st.rch v t = true ∨ st.rch y t = true ∨ st.comp y t = true) ∧
      (st.rch v y = false → ∀ t, (st.rch y t = true ∨ st.comp y t = true) → R v t = true) := by
  unfold absorb
  by_cases h : st.rch v y = true
  · rw [if_pos h]
    refine ⟨st.rch, rfl, fun _ _ => rfl, fun _ ht => ht, fun t ht => Or.inl ht, ?_⟩
    intro hf
    rw [h] at hf
    exact absurd hf (by simp)
  · rw [if_neg h]
    refine ⟨upd st.rch v (fun t => st.rch v t || st.rch y t || st.comp y t), rfl, ?_, ?_, ?_, ?_⟩
    · intro u hu
      exact upd_ne _ _ hu
    · intro t ht
      simp [upd, ht]
    · intro t ht
      simp only [upd_same, Bool.or_eq_true] at ht
      rcases ht with (h1 | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · intro _ t ht
      simp only [upd_same, Bool.or_eq_true]
      rcases ht with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1

/-- The shape of the effect of `absorbAll`: only `reach[v]` changes, and only upwards by entries of the list. -/
theorem absorbAll_form (v : Fin n) : ∀ (ys : List (Fin n)) (st : NSt n),
    ∃ R, absorbAll v ys st = { st with rch := R } ∧ (∀ u, u ≠ v → R u = st.rch u)
  | [], st => ⟨st.rch, rfl, fun _ _ => rfl⟩
  | y :: ys, st => by
    obtain ⟨R1, h1, f1, _⟩ := absorb_form v y st
    obtain ⟨R2, h2, f2⟩ := absorbAll_form v ys (absorb v y st)
    refine ⟨R2, ?_, ?_⟩
    · show absorbAll v ys (absorb v y st) = _
      rw [h2, h1]
    · intro u hu
      rw [f2 u hu, h1]
      exact f1 u hu

/-- The invariant of the merging loop. -/
structure MInv (st2 : NSt n) (v : Fin n) (rv0 : Fin n → Prop) (L : Fin n → Prop) (st : NSt n) : Prop where
  frame : ∀ e, e ≠ v → st.comp e = st2.comp e ∧ st.rch e = st2.rch e
  a : ∀ e, L e → ∀ t, Tset st2 e t → st.rch v t = true
  b : ∀ t, st.rch v t = true → rv0 t ∨ ∃ e, L e ∧ Tset st2 e t
  mono : ∀ t, rv0 t → st.rch v t = true

theorem MInv.congr {st2 : NSt n} {v : Fin n} {rv0 L : Fin n → Prop} {st st' : NSt n}
    (h : MInv st2 v rv0 L st) (hc : st'.comp = st.comp) (hr : st'.rch = st.rch) : MInv st2 v rv0 L st' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    rw [hc, hr]; exact h.frame e he
  · intro e he t ht
    rw [hr]; exact h.a e he t ht
  · intro t ht
    rw [hr] at ht; exact h.b t ht
  · intro t ht
    rw [hr]; exact h.mono t ht

theorem MInv.congrL {st2 : NSt n} {v : Fin n} {rv0 L L' : Fin n → Prop} {st : NSt n}
    (h : MInv st2 v rv0 L st) (h1 : ∀ e, L e → L' e) (h2 : ∀ e, L' e → L e) : MInv st2 v rv0 L' st :=
  ⟨h.frame, fun e he => h.a e (h2 e he), fun t ht => by
    rcases h.b t ht with h0 | ⟨e, hLe, hT⟩
    · exact Or.inl h0
    · exact Or.inr ⟨e, h1 e hLe, hT⟩, h.mono⟩

/-- Absorbing one entry (closed under reachability within the entries `E`). -/
theorem MInv.step {st2 : NSt n} {v : Fin n} {rv0 L E : Fin n → Prop} {st : NSt n}
    (h : MInv st2 v rv0 L st) (y : Fin n) (hy : E y) (hLE : ∀ e, L e → E e) (hne : ∀ e, E e → e ≠ v)
    (hcl : ∀ e, E e → ∀ e', E e' → Tset st2 e e' → ∀ t, Tset st2 e' t → Tset st2 e t)
    (hroot : ∀ e, E e → rv0 e → False) :
    MInv st2 v rv0 (fun e => e = y ∨ L e) (Nuutila.absorb v y st) := by
  obtain ⟨R, hR, f, mono, sound, compl⟩ := absorb_form v y st
  rw [hR]
  have hyv : y ≠ v := hne y hy
  obtain ⟨hcy, hry⟩ := h.frame y hyv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨c, r⟩ := h.frame e he
    exact ⟨c, by rw [show ({ st with rch := R } : NSt n).rch e = R e from rfl, f e he]; exact r⟩
  · intro e he t ht
    show R v t = true
    rcases he with hey | he
    · have ht' : Tset st2 y t := hey ▸ ht
      by_cases hs : st.rch v y = true
      · rcases h.b y hs with h0 | ⟨e', hLe', hTe'⟩
        · exact absurd h0 (hroot y hy)
        · exact mono t (h.a e' hLe' t (hcl e' (hLE e' hLe') y hy hTe' t ht'))
      · have hs' : st.rch v y = false := by
          cases hh : st.rch v y
          · rfl
          · exact absurd hh hs
        apply compl hs' t
        rcases ht' with h1 | h1
        · exact Or.inr (by rw [hcy]; exact h1)
        · exact Or.inl (by rw [hry]; exact h1)
    · exact mono t (h.a e he t ht)
  · intro t ht
    show _ ∨ ∃ e, (e = y ∨ L e) ∧ Tset st2 e t
    rcases sound t ht with h1 | h1 | h1
    · rcases h.b t h1 with h0 | ⟨e, hLe, hT⟩
      · exact Or.inl h0
      · exact Or.inr ⟨e, Or.inr hLe, hT⟩
    · exact Or.inr ⟨y, Or.inl rfl, Or.inr (by rw [← hry]; exact h1)⟩
    · exact Or.inr ⟨y, Or.inl rfl, Or.inl (by rw [← hcy]; exact h1)⟩
  · intro t ht
    exact mono t (h.mono t ht)

theorem MInv.steps {st2 : NSt n} {v : Fin n} {rv0 L E : Fin n → Prop} (hne : ∀ e, E e → e ≠ v)
    (hcl : ∀ e, E e → ∀ e', E e' → Tset st2 e e' → ∀ t, Tset st2 e' t → Tset st2 e t)
    (hroot : ∀ e, E e → rv0 e → False) :
    ∀ (ys : List (Fin n)) (st : NSt n), MInv st2 v rv0 L st → (∀ y ∈ ys, E y) → (∀ e, L e → E e) →
      MInv st2 v rv0 (fun e => e ∈ ys ∨ L e) (Nuutila.absorbAll v ys st)
  | [], st, h, _, _ => by
    refine ⟨h.frame, fun e he => h.a e (by simpa using he), fun t ht => ?_, h.mono⟩
    rcases h.b t ht with h0 | ⟨e, hLe, hT⟩
    · exact Or.inl h0
    · exact Or.inr ⟨e, by simpa using hLe, hT⟩
  | y :: ys, st, h, hys, hLE => by
    have h1 := h.step (E := E) y (hys y List.mem_cons_self) hLE hne hcl hroot
    have hLE' : ∀ e, (e = y ∨ L e) → E e := by
      intro e he
      rcases he with rfl | he
      · exact hys _ List.mem_cons_self
      · exact hLE e he
    have h2 := MInv.steps hne hcl hroot ys (Nuutila.absorb v y st) h1 (fun z hz => hys z (List.mem_cons_of_mem _ hz)) hLE'
    show MInv st2 v rv0 (fun e => e ∈ y :: ys ∨ L e) (Nuutila.absorbAll v ys (Nuutila.absorb v y st))
    refine ⟨h2.frame, fun e he => h2.a e ?_, fun t ht => ?_, h2.mono⟩
    · rcases he with he | he
      · rcases List.mem_cons.1 he with rfl | he
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl he
      · exact Or.inr (Or.inr he)
    · rcases h2.b t ht with h0 | ⟨e, hLe, hT⟩
      · exact Or.inl h0
      · refine Or.inr ⟨e, ?_, hT⟩
        rcases hLe with he | he
        · exact Or.inl (List.mem_cons_of_mem _ he)
        · rcases he with rfl | he
          · exact Or.inl List.mem_cons_self
          · exact Or.inr he

/-- The whole loop: `reach[v]` absorbs the entries; the result only differs in `sc` and `reach[v]`. -/
theorem mergeLoop_spec {st2 : NSt n} {v : Fin n} {rv0 E : Fin n → Prop} (hne : ∀ e, E e → e ≠ v)
    (hcl : ∀ e, E e → ∀ e', E e' → Tset st2 e e' → ∀ t, Tset st2 e' t → Tset st2 e t)
    (hroot : ∀ e, E e → rv0 e → False) :
    ∀ (Y base : List (Fin n)) (l : List (Fin n)) (st : NSt n), st.sc = Y ++ base → (∀ e ∈ Y, E e) →
      (∀ e ∈ l, E e) → MInv st2 v rv0 (fun e => e ∈ l) st →
      ∃ R, mergeLoop v Y.length l st = { st with sc := base, rch := R } ∧ (∀ u, u ≠ v → R u = st.rch u) ∧
        MInv st2 v rv0 (fun e => e ∈ Y ∨ e ∈ l) { st with sc := base, rch := R }
  | [], base, l, st, hsc, _, _, h => by
    refine ⟨st.rch, ?_, fun _ _ => rfl, ?_⟩
    · have : st = { st with sc := base, rch := st.rch } := by
        cases st; simp at hsc ⊢; exact hsc
      simp only [List.length_nil, mergeLoop]
      exact this
    · refine ⟨h.frame, fun e he => h.a e (by simpa using he), fun t ht => ?_, h.mono⟩
      rcases h.b t ht with h0 | ⟨e, hLe, hT⟩
      · exact Or.inl h0
      · exact Or.inr ⟨e, by simpa using hLe, hT⟩
  | x :: Y, base, l, st, hsc, hY, hl, h => by
    have hxE : E x := hY x List.mem_cons_self
    have hscx : st.sc = x :: (Y ++ base) := by simpa using hsc
    let l' := l.insert x
    have hl' : ∀ e ∈ l', E e := by
      intro e he
      rcases List.mem_insert_iff.1 he with rfl | he
      · exact hxE
      · exact hl e he
    let ys := l'.mergeSort (fun a b => decide (st.idx b ≤ st.idx a))
    have hys : ∀ y ∈ ys, E y := fun y hy => hl' y (List.mem_mergeSort.1 hy)
    obtain ⟨R1, hR1, f1⟩ := absorbAll_form v ys { st with sc := Y ++ base }
    have hM0 : MInv st2 v rv0 (fun e => e ∈ l) ({ st with sc := Y ++ base } : NSt n) := h.congr rfl rfl
    have hM1 := MInv.steps hne hcl hroot ys { st with sc := Y ++ base } hM0 hys (fun e he => hl e he)
    rw [hR1] at hM1
    have hLl' : MInv st2 v rv0 (fun e => e ∈ l') ({ st with sc := Y ++ base, rch := R1 } : NSt n) := by
      refine ⟨hM1.frame, fun e he => hM1.a e ?_, fun t ht => ?_, hM1.mono⟩
      · exact Or.inl (List.mem_mergeSort.2 he)
      · rcases hM1.b t ht with h0 | ⟨e, hLe, hT⟩
        · exact Or.inl h0
        · refine Or.inr ⟨e, ?_, hT⟩
          rcases hLe with he | he
          · exact List.mem_mergeSort.1 he
          · exact List.mem_insert_of_mem he
    obtain ⟨R2, hR2, f2, hM2⟩ := mergeLoop_spec hne hcl hroot Y base l' { st with sc := Y ++ base, rch := R1 } rfl
      (fun e he => hY e (List.mem_cons_of_mem _ he)) hl' hLl'
    refine ⟨R2, ?_, ?_, ?_⟩
    · have : mergeLoop v (x :: Y).length l st = mergeLoop v Y.length l' { st with sc := Y ++ base, rch := R1 } := by
        simp only [List.length_cons, mergeLoop, hscx]
        rw [← hR1]
      rw [this, hR2]
    · intro u hu
      rw [f2 u hu]
      exact f1 u hu
    · refine hM2.congrL ?_ ?_
      · intro e he
        rcases he with he | he
        · exact Or.inl (List.mem_cons_of_mem _ he)
        · rcases List.mem_insert_iff.1 he with rfl | he
          · exact Or.inl List.mem_cons_self
          · exact Or.inr he
      · intro e he
        rcases he with he | he
        · rcases List.mem_cons.1 he with rfl | he
          · exact Or.inr (List.mem_insert_self)
          · exact Or.inl he
        · exact Or.inr (List.mem_insert_of_mem he)

theorem foldl_insert_mem (x : Fin n) : ∀ (Y l : List (Fin n)), x ∈ Y.foldl (fun l x => l.insert x) l ↔ x ∈ l ∨ x ∈ Y
  | [], l => by simp
  | y :: Y, l => by
    simp only [List.foldl_cons]
    rw [foldl_insert_mem x Y (l.insert y), List.mem_insert_iff, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

theorem popSet_mem (x : Fin n) (Y : List (Fin n)) : x ∈ popSet Y ↔ x ∈ Y := by
  unfold popSet
  rw [foldl_insert_mem]
  simp

/-- The repaired merging loop (E29): `reach[v]` absorbs the popped entries, in one sorted pass. -/
theorem mergeFix_spec {st2 : NSt n} {v : Fin n} {rv0 E : Fin n → Prop} (hne : ∀ e, E e → e ≠ v)
    (hcl : ∀ e, E e → ∀ e', E e' → Tset st2 e e' → ∀ t, Tset st2 e' t → Tset st2 e t)
    (hroot : ∀ e, E e → rv0 e → False) (Y base : List (Fin n)) (st : NSt n) (hsc : st.sc = Y ++ base)
    (hY : ∀ e ∈ Y, E e) (h : MInv st2 v rv0 (fun e => e ∈ ([] : List (Fin n))) st) :
    ∃ R, mergeFix v Y.length st = { st with sc := base, rch := R } ∧ (∀ u, u ≠ v → R u = st.rch u) ∧
      MInv st2 v rv0 (fun e => e ∈ Y ∨ e ∈ ([] : List (Fin n))) { st with sc := base, rch := R } := by
  let ys := (popSet Y).mergeSort (fun a b => decide (st.idx b ≤ st.idx a))
  have hys : ∀ y ∈ ys, E y := fun y hy => hY y ((popSet_mem y Y).1 (List.mem_mergeSort.1 hy))
  have hmem : ∀ y, y ∈ ys ↔ y ∈ Y := fun y => (List.mem_mergeSort).trans (popSet_mem y Y)
  obtain ⟨R1, hR1, f1⟩ := absorbAll_form v ys { st with sc := base }
  have hM0 : MInv st2 v rv0 (fun e => e ∈ ([] : List (Fin n))) ({ st with sc := base } : NSt n) := h.congr rfl rfl
  have hM1 := MInv.steps hne hcl hroot ys { st with sc := base } hM0 hys (fun e he => by simp at he)
  rw [hR1] at hM1
  have hfix : mergeFix v Y.length st = { st with sc := base, rch := R1 } := by
    unfold mergeFix
    rw [hsc, List.take_left, List.drop_left]
    exact hR1
  refine ⟨R1, hfix, f1, ?_⟩
  refine hM1.congrL ?_ ?_
  · intro e he
    rcases he with he | he
    · exact Or.inl ((hmem e).1 he)
    · exact Or.inr he
  · intro e he
    rcases he with he | he
    · exact Or.inl ((hmem e).2 he)
    · exact Or.inr he

end Nuutila

end

end SccReach
