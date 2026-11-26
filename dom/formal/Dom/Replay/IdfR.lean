module

public import Dom.Inc.Idf
public import Dom.Inc.DJ
public import Dom.Replay.Walks

/-! The iterated dominance frontier on the tree without the detached subtree (round D06, detach replay).

After the unreachable subtree `R` is cut out of the tree, `compute_idf` of the replay runs on the dominator
tree and the J-edges *without* `R`: only J-edges whose source and target lie outside `R` are visible.
`IdfR H r R y` is the closure of `{y}` under the restricted frontier `DFrR`.

* `dfjR_iff_dfrR` -- the algorithmic (J-edge) form agrees with the declarative one;
* `IdfR.to_idf` -- the restricted closure is contained in the unrestricted one;
* `IdfR.trans` -- the closure is transitive;
* `idfR_of_walk` -- an immediate dominator avoided by a walk that stays outside `R` puts the endpoint into the
  restricted closure. -/

namespace Dom

public section

variable {n : Nat} {H : Graph n} {r y u w a p b v : Fin n} {R : Fin n → Prop}

/-- The restricted dominance frontier: the witness predecessor and the vertex lie outside `R`. -/
@[expose] def DFrR (H : Graph n) (r : Fin n) (R : Fin n → Prop) (a w : Fin n) : Prop :=
  ∃ p, H p w ∧ ¬ R p ∧ ¬ R w ∧ Reach H r p ∧ Dom H r a p ∧ ¬ (Dom H r a w ∧ a ≠ w)

/-- `{y} ∪ IDF({y})` on the tree without `R`. -/
inductive IdfR (H : Graph n) (r : Fin n) (R : Fin n → Prop) (y : Fin n) : Fin n → Prop
  | base : IdfR H r R y y
  | step {a w : Fin n} : IdfR H r R y a → DFrR H r R a w → IdfR H r R y w

/-- The algorithmic frontier test on the J-edges outside `R`. -/
@[expose] def DFjR (H : Graph n) (r : Fin n) (R : Fin n → Prop) (a w : Fin n) : Prop :=
  ∃ t, JEdge H r t w ∧ ¬ R t ∧ ¬ R w ∧ Dom H r a t ∧ sdomCnt H r w ≤ sdomCnt H r a

theorem dfjR_iff_dfrR : DFjR H r R a w ↔ DFrR H r R a w := by
  constructor
  · rintro ⟨t, ⟨e, hr, _⟩, ht, hw, hat, hle⟩
    refine ⟨t, e, ht, hw, hr, hat, fun ⟨h1, h2⟩ => ?_⟩
    have := sdomCnt_lt h1 h2
    omega
  · rintro ⟨p, ep, hp, hw, hr, hap, hn⟩
    refine ⟨p, ⟨ep, hr, fun hi => ?_⟩, hp, hw, hap, level_le_df ⟨p, ep, hr, hap, hn⟩⟩
    have haw : Dom H r a w := dom_trans hap hi.2.1
    have : a = w := Classical.byContradiction fun hne => hn ⟨haw, hne⟩
    subst this
    exact hi.1 (dom_antisymm hi.2.1 hap)

theorem DFrR.to_dfr (h : DFrR H r R a w) : DFr H r a w := by
  obtain ⟨p, ep, _, _, hr, hap, hn⟩ := h
  exact ⟨p, ep, hr, hap, hn⟩

theorem IdfR.to_idf (h : IdfR H r R y w) : Idf H r y w := by
  induction h with
  | base => exact Idf.base
  | step _ hdf ih => exact Idf.step ih hdf.to_dfr

theorem IdfR.trans {a w : Fin n} (h1 : IdfR H r R y a) (h2 : IdfR H r R a w) : IdfR H r R y w := by
  induction h2 with
  | base => exact h1
  | step _ hdf ih => exact IdfR.step ih hdf

theorem IdfR.not_R {w : Fin n} (hy : ¬ R y) (h : IdfR H r R y w) : ¬ R w := by
  cases h with
  | base => exact hy
  | step _ hdf => exact hdf.choose_spec.2.2.1

/-- A walk that avoids `u` and stays below it, with an extra predicate `T`, keeps `T`. -/
theorem PthL.inside_and {T : Fin n → Prop} (hr : Reach H r y) {k : Nat}
    (q : PthL H (fun t => t ≠ u ∧ T t) y w k) :
    Dom H r u w → PthL H (fun t => (t ≠ u ∧ Dom H r u t) ∧ T t) y w k := by
  induction q with
  | refl s => intro h; exact PthL.refl ⟨⟨s.1, h⟩, s.2⟩
  | step q' e s ih =>
    rename_i v0 w0 k0
    intro h
    have hv0 : Reach H r v0 := by
      obtain ⟨k1, p1⟩ := hr
      exact ⟨k1 + k0, p1.append (q'.mono fun _ _ => trivial)⟩
    exact PthL.step (ih (entry h s.1 e hv0)) e ⟨⟨s.1, h⟩, s.2⟩

/-- Along a walk below `u` that stays outside `R`, some element of the restricted closure dominates the
current vertex and lies strictly below `u`. -/
theorem idfR_walk (hy : Reach H r y) {k : Nat}
    (q : PthL H (fun t => (t ≠ u ∧ Dom H r u t) ∧ ¬ R t) y v k) :
    ∃ a, IdfR H r R y a ∧ Dom H r a v ∧ a ≠ u ∧ Dom H r u a ∧ ¬ R a := by
  induction q with
  | refl s => exact ⟨_, IdfR.base, dom_self hy, s.1.1, s.1.2, s.2⟩
  | step q' e s ih =>
    rename_i v0 w0 k0
    obtain ⟨a, hIa, hav, hau, hua, hRa⟩ := ih
    by_cases hd : Dom H r a w0
    · exact ⟨a, hIa, hd, hau, hua, hRa⟩
    · exact ⟨w0, IdfR.step hIa ⟨v0, e, q'.tgt.2, s.2, hav.reach, hav, fun h => hd h.1⟩,
        dom_self s.1.2.reach, s.1.1, s.1.2, s.2⟩

/-- **An immediate dominator avoided by a walk outside `R` puts `w` into the restricted closure.** -/
theorem idfR_of_walk (hy : Reach H r y) (hu : IDom H r u w) {k : Nat}
    (q : PthL H (fun t => t ≠ u ∧ ¬ R t) y w k) : IdfR H r R y w := by
  have qi := PthL.inside_and hy q hu.2.1
  cases qi with
  | refl s => exact IdfR.base
  | step q' e s =>
    obtain ⟨a, hIa, hav, hau, hua, _⟩ := idfR_walk hy q'
    refine IdfR.step hIa ⟨_, e, q'.tgt.2, s.2, hav.reach, hav, fun ⟨haw, hne⟩ => hau ?_⟩
    exact dom_antisymm (hu.2.2 a hne haw) hua

end

end Dom
