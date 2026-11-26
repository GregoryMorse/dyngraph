module

public import Dom.Basic.Graph

/-! Walk surgery for the detach replay (round D06).

* `PthL.split_first` -- split at the *first* occurrence of a vertex `b`: the prefix before `b` avoids `b`;
* `PthL.split_pred` -- split at the *last* vertex satisfying a predicate `Q`: after it the walk stays outside `Q`;
* `PthL.mono_on` -- change the graph on the edges that start in a set the walk stays in. -/

namespace Dom

public section

variable {n : Nat} {G G' : Graph n} {S : Fin n → Prop} {u v : Fin n} {k : Nat}

/-- **Splitting at the first occurrence.**  A walk either avoids `b`, or it is a prefix avoiding `b` (or empty,
if it starts at `b`), one edge into `b`, and a suffix from `b`. -/
theorem PthL.split_first (b : Fin n) (p : PthL G S u v k) :
    PthL G (fun x => S x ∧ x ≠ b) u v k ∨
      ∃ k1 k2, k = k1 + k2 ∧ PthL G S b v k2 ∧
        ((u = b ∧ k1 = 0) ∨
          ∃ a k1', k1 = k1' + 1 ∧ PthL G (fun x => S x ∧ x ≠ b) u a k1' ∧ G a b) := by
  induction p with
  | refl s =>
    by_cases h : u = b
    · subst h; exact Or.inr ⟨0, 0, rfl, PthL.refl s, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl (PthL.refl ⟨s, h⟩)
  | step p e s ih =>
    rename_i v0 w0 k0
    rcases ih with ih | ⟨k1, k2, hk, p2, pre⟩
    · by_cases hw : w0 = b
      · subst hw
        exact Or.inr ⟨k0 + 1, 0, rfl, PthL.refl s, Or.inr ⟨v0, k0, rfl, ih, e⟩⟩
      · exact Or.inl (PthL.step ih e ⟨s, hw⟩)
    · exact Or.inr ⟨k1, k2 + 1, by omega, PthL.step p2 e s, pre⟩

/-- **Splitting at the last vertex of a set `Q`.**  A walk either stays outside `Q`, or it is a prefix ending in
`Q`, followed by nothing or by one edge out of that vertex and a suffix that stays outside `Q`. -/
theorem PthL.split_pred (Q : Fin n → Prop) (p : PthL G S u v k) :
    PthL G (fun x => S x ∧ ¬ Q x) u v k ∨
      ∃ k1 k2 s', k = k1 + k2 ∧ PthL G S u s' k1 ∧ Q s' ∧
        ((v = s' ∧ k2 = 0) ∨
          ∃ t k2', k2 = k2' + 1 ∧ G s' t ∧ PthL G (fun x => S x ∧ ¬ Q x) t v k2') := by
  induction p with
  | refl s =>
    by_cases h : Q u
    · exact Or.inr ⟨0, 0, u, rfl, PthL.refl s, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl (PthL.refl ⟨s, h⟩)
  | step p e s ih =>
    rename_i v0 w0 k0
    by_cases hw : Q w0
    · exact Or.inr ⟨k0 + 1, 0, w0, rfl, PthL.step p e s, hw, Or.inl ⟨rfl, rfl⟩⟩
    · rcases ih with ih | ⟨k1, k2, s', hk, p1, hs', tail⟩
      · exact Or.inl (PthL.step ih e ⟨s, hw⟩)
      · rcases tail with ⟨hv, hk2⟩ | ⟨t, k2', hk2, eb, q⟩
        · subst hv
          subst hk2
          exact Or.inr ⟨k1, 1, v0, by omega, p1, hs', Or.inr ⟨w0, 0, rfl, e, PthL.refl ⟨s, hw⟩⟩⟩
        · exact Or.inr ⟨k1, k2 + 1, s', by omega, p1, hs',
            Or.inr ⟨t, k2' + 1, by omega, eb, PthL.step q e ⟨s, hw⟩⟩⟩

/-- Change the graph on edges that start inside `T`, along a walk that stays inside `T`. -/
theorem PthL.mono_on {T : Fin n → Prop} (h : ∀ a b, T a → G a b → G' a b)
    (p : PthL G (fun x => S x ∧ T x) u v k) : PthL G' (fun x => S x ∧ T x) u v k := by
  induction p with
  | refl s => exact PthL.refl s
  | step p' e s ih => exact PthL.step ih (h _ _ p'.tgt.2 e) s

end

end Dom
