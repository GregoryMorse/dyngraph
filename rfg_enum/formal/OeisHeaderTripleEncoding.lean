module
public import ReturnSeriesGraphCounts

@[expose] public section

/-! Literal acyclic graph/set triples and the graph obtained by adding a
distinguished header. The base vertex type excludes precisely that header;
no absent vertices or irrelevant relation entries occur in the payload. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev OeisHeaderBase (V : Type u) (h : V) := {v : V // v ≠ h}

def OeisHeaderTriplePayload (V : Type u) (h : V) :=
  (OeisHeaderBase V h → OeisHeaderBase V h → Prop) ×
    ((OeisHeaderBase V h → Prop) × (OeisHeaderBase V h → Prop))

def oeisHeaderAugmentation {h : V} (payload : OeisHeaderTriplePayload V h)
    (a b : V) : Prop :=
  (∃ ha : a ≠ h, ∃ hb : b ≠ h, payload.1 ⟨a, ha⟩ ⟨b, hb⟩) ∨
    (a = h ∧ ∃ hb : b ≠ h, payload.2.1 ⟨b, hb⟩) ∨
    (b = h ∧ ∃ ha : a ≠ h, payload.2.2 ⟨a, ha⟩)

theorem oeis_header_augmentation_internal {h : V} (payload : OeisHeaderTriplePayload V h)
    (a b : OeisHeaderBase V h) :
    oeisHeaderAugmentation payload a.val b.val ↔ payload.1 a b := by
  constructor
  · intro edge
    rcases edge with ⟨_, _, edge⟩ | ⟨same, _⟩ | ⟨same, _⟩
    · exact edge
    · exact False.elim (a.property same)
    · exact False.elim (b.property same)
  · exact fun edge => Or.inl ⟨a.property, b.property, edge⟩

theorem oeis_header_augmentation_outgoing {h : V} (payload : OeisHeaderTriplePayload V h)
    (a : OeisHeaderBase V h) :
    oeisHeaderAugmentation payload h a.val ↔ payload.2.1 a := by
  constructor
  · intro edge
    rcases edge with ⟨absent, _, _⟩ | ⟨_, _, edge⟩ | ⟨same, _⟩
    · exact False.elim (absent rfl)
    · exact edge
    · exact False.elim (a.property same)
  · exact fun edge => Or.inr (Or.inl ⟨rfl, a.property, edge⟩)

theorem oeis_header_augmentation_incoming {h : V} (payload : OeisHeaderTriplePayload V h)
    (a : OeisHeaderBase V h) :
    oeisHeaderAugmentation payload a.val h ↔ payload.2.2 a := by
  constructor
  · intro edge
    rcases edge with ⟨_, absent, _⟩ | ⟨same, _⟩ | ⟨_, _, edge⟩
    · exact False.elim (absent rfl)
    · exact False.elim (a.property same)
    · exact edge
  · exact fun edge => Or.inr (Or.inr ⟨rfl, a.property, edge⟩)

theorem oeis_header_augmentation_no_header_loop {h : V} (payload : OeisHeaderTriplePayload V h) :
    ¬ oeisHeaderAugmentation payload h h := by
  intro edge
  rcases edge with ⟨absent, _, _⟩ | ⟨_, absent, _⟩ | ⟨_, absent, _⟩
  all_goals exact absent rfl

def extractOeisHeaderTriple {h : V} (relation : V → V → Prop) : OeisHeaderTriplePayload V h :=
  (inducedRelation relation (fun v => v ≠ h),
    (fun a => relation h a.val, fun a => relation a.val h))

theorem oeis_header_extract_augmentation {h : V} (payload : OeisHeaderTriplePayload V h) :
    extractOeisHeaderTriple (oeisHeaderAugmentation payload) = payload := by
  apply Prod.ext
  · funext a b
    exact propext (oeis_header_augmentation_internal payload a b)
  · apply Prod.ext
    · funext a
      exact propext (oeis_header_augmentation_outgoing payload a)
    · funext a
      exact propext (oeis_header_augmentation_incoming payload a)

theorem oeis_header_augmentation_extract {h : V} (relation : V → V → Prop)
    (noHeaderLoop : ¬ relation h h) :
    oeisHeaderAugmentation (extractOeisHeaderTriple (h := h) relation) = relation := by
  funext a b
  apply propext
  by_cases ah : a = h
  · subst a
    by_cases bh : b = h
    · subst b
      exact ⟨fun edge => False.elim (oeis_header_augmentation_no_header_loop _ edge),
        fun edge => False.elim (noHeaderLoop edge)⟩
    · exact oeis_header_augmentation_outgoing _ ⟨b, bh⟩
  · by_cases bh : b = h
    · subst b
      exact oeis_header_augmentation_incoming _ ⟨a, ah⟩
    · exact oeis_header_augmentation_internal _ ⟨a, ah⟩ ⟨b, bh⟩

theorem oeis_acyclic_induced_delete_iff {h : V} (relation : V → V → Prop) :
    Acyclic (inducedRelation relation (fun v => v ≠ h)) ↔
      Acyclic (deleteVertex relation h) := by
  constructor
  · intro acyclic a b edge back
    exact acyclic ⟨a, edge.1⟩ ⟨b, edge.2.1⟩ edge.2.2
      (reach_subtype_lift (E := relation) (S := fun v => v ≠ h) edge.2.1 edge.1 back)
  · intro acyclic a b edge back
    exact acyclic a.val b.val ⟨a.property, b.property, edge⟩
      (reach_map Subtype.val (fun x y edge => ⟨x.property, y.property, edge⟩) back)

theorem oeis_header_augmentation_flat_iff {h : V} (payload : OeisHeaderTriplePayload V h) :
    Acyclic (deleteVertex (oeisHeaderAugmentation payload) h) ↔ Acyclic payload.1 := by
  have extracted := congrArg Prod.fst (oeis_header_extract_augmentation payload)
  change inducedRelation (oeisHeaderAugmentation payload) (fun v => v ≠ h) = payload.1 at extracted
  rw [← extracted]
  exact (oeis_acyclic_induced_delete_iff _).symm

theorem oeis_header_augmentation_loopless {h : V} (payload : OeisHeaderTriplePayload V h)
    (acyclic : Acyclic payload.1) : ∀ v, ¬ oeisHeaderAugmentation payload v v := by
  intro v edge
  by_cases same : v = h
  · subst v
    exact oeis_header_augmentation_no_header_loop payload edge
  · exact acyclic ⟨v, same⟩ ⟨v, same⟩
      ((oeis_header_augmentation_internal payload ⟨v, same⟩ ⟨v, same⟩).mp edge) Reach.refl

end ReducibleFlow.Formal

