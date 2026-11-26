module

/-! Graphs and walks (round D01).

A graph on the vertices `Fin n` is its edge relation.  `PthL G S u v k` is a walk of length `k` from `u`
to `v` all of whose vertices satisfy `S`; reachability and "avoiding a vertex" are walks in `S = ⊤` and
`S = (· ≠ a)`.  The splitting lemma `pth_avoid_or_split` is the only walk surgery the dominator
theory needs: a walk either avoids a vertex or splits at it, with the suffix and prefix lengths adding
up to the whole. -/

namespace Dom

public section

/-- A directed graph on `Fin n`: its edge relation. -/
@[expose] def Graph (n : Nat) : Type := Fin n → Fin n → Prop

namespace Graph

variable {n : Nat}

/-- The graph with the edge `(a, b)` added. -/
@[expose] def ins (G : Graph n) (a b : Fin n) : Graph n := fun x y => G x y ∨ (x = a ∧ y = b)

/-- The graph with the edge `(a, b)` removed. -/
@[expose] def del (G : Graph n) (a b : Fin n) : Graph n := fun x y => G x y ∧ ¬ (x = a ∧ y = b)

theorem ins_edge (G : Graph n) (a b x y : Fin n) : G.ins a b x y ↔ G x y ∨ (x = a ∧ y = b) := Iff.rfl

theorem del_edge (G : Graph n) (a b x y : Fin n) : G.del a b x y ↔ G x y ∧ ¬ (x = a ∧ y = b) :=
  Iff.rfl

end Graph

/-- A walk of length `k` from `u` to `v` all of whose vertices satisfy `S`. -/
inductive PthL {n : Nat} (G : Graph n) (S : Fin n → Prop) : Fin n → Fin n → Nat → Prop
  | refl {u : Fin n} : S u → PthL G S u u 0
  | step {u v w : Fin n} {k : Nat} : PthL G S u v k → G v w → S w → PthL G S u w (k + 1)

namespace PthL

variable {n : Nat} {G : Graph n} {S T : Fin n → Prop} {u v w : Fin n} {k j : Nat}

theorem src (p : PthL G S u v k) : S u := by
  induction p with
  | refl h => exact h
  | step _ _ _ ih => exact ih

theorem tgt (p : PthL G S u v k) : S v := by
  cases p with
  | refl h => exact h
  | step _ _ h => exact h

theorem zero (p : PthL G S u v 0) : u = v := by
  cases p with
  | refl _ => rfl

theorem append (p : PthL G S u v k) (q : PthL G S v w j) : PthL G S u w (k + j) := by
  induction q with
  | refl _ => exact p
  | step _ e h ih => exact PthL.step ih e h

theorem mono (h : ∀ x, S x → T x) (p : PthL G S u v k) : PthL G T u v k := by
  induction p with
  | refl s => exact PthL.refl (h _ s)
  | step _ e s ih => exact PthL.step ih e (h _ s)

theorem edge (e : G u v) (hu : S u) (hv : S v) : PthL G S u v 1 :=
  PthL.step (PthL.refl hu) e hv

/-- Monotonicity in the graph. -/
theorem graph_mono {G' : Graph n} (h : ∀ x y, G x y → G' x y) (p : PthL G S u v k) :
    PthL G' S u v k := by
  induction p with
  | refl s => exact PthL.refl s
  | step _ e s ih => exact PthL.step ih (h _ _ e) s

/-- **Splitting at a vertex.**  A walk either avoids `b` or splits at an occurrence of `b` into a prefix
and a suffix whose lengths add up to the length of the walk. -/
theorem avoid_or_split (b : Fin n) (p : PthL G S u v k) :
    PthL G (fun x => S x ∧ x ≠ b) u v k ∨
      ∃ k1 k2, k = k1 + k2 ∧ PthL G S u b k1 ∧ PthL G S b v k2 := by
  induction p with
  | refl s =>
    by_cases h : u = b
    · subst h; exact Or.inr ⟨0, 0, rfl, PthL.refl s, PthL.refl s⟩
    · exact Or.inl (PthL.refl ⟨s, h⟩)
  | step p e s ih =>
    rename_i v0 w0 k0
    by_cases hw : w0 = b
    · subst hw
      exact Or.inr ⟨k0 + 1, 0, rfl, PthL.step p e s, PthL.refl s⟩
    · rcases ih with ih | ⟨k1, k2, hk, p1, p2⟩
      · exact Or.inl (PthL.step ih e ⟨s, hw⟩)
      · exact Or.inr ⟨k1, k2 + 1, by omega, p1, PthL.step p2 e s⟩

/-- **Splitting at the last occurrence.**  A walk either avoids `b`, or splits into a prefix ending at `b`
and a suffix that is empty (`v = b`) or leaves `b` by one edge and never returns to `b`. -/
theorem split_last (b : Fin n) (p : PthL G S u v k) :
    PthL G (fun x => S x ∧ x ≠ b) u v k ∨
      ∃ k1 k2, k = k1 + k2 ∧ PthL G S u b k1 ∧
        ((v = b ∧ k2 = 0) ∨
          ∃ b' k2', k2 = k2' + 1 ∧ G b b' ∧ PthL G (fun x => S x ∧ x ≠ b) b' v k2') := by
  induction p with
  | refl s =>
    by_cases h : u = b
    · subst h; exact Or.inr ⟨0, 0, rfl, PthL.refl s, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl (PthL.refl ⟨s, h⟩)
  | step p e s ih =>
    rename_i v0 w0 k0
    by_cases hw : w0 = b
    · subst hw
      exact Or.inr ⟨k0 + 1, 0, rfl, PthL.step p e s, Or.inl ⟨rfl, rfl⟩⟩
    · rcases ih with ih | ⟨k1, k2, hk, p1, tail⟩
      · exact Or.inl (PthL.step ih e ⟨s, hw⟩)
      · rcases tail with ⟨hv, hk2⟩ | ⟨b', k2', hk2, eb, q⟩
        · subst hv
          subst hk2
          exact Or.inr ⟨k1, 1, by omega, p1, Or.inr ⟨w0, 0, rfl, e, PthL.refl ⟨s, hw⟩⟩⟩
        · exact Or.inr ⟨k1, k2 + 1, by omega, p1,
            Or.inr ⟨b', k2' + 1, by omega, eb, PthL.step q e ⟨s, hw⟩⟩⟩

end PthL

end

end Dom
