module
public import TerminalEntryEndpointEvaluation

@[expose] public section

/-! Physical carrier inverses for the actual terminal numeric operands:
inner ordinary vertices are selected remaining positions; exterior
vertices other than a are exactly their complement. Equal masses never
identify original vertices before the explicit multiset grouping. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev TerminalEntrySelectedRemaining {a b : V} (data : TerminalBlockEntryChoice a b) :=
  {vertex : TerminalEntryRemainder (terminalEntryOfBlock data) // data.fst.val vertex.val.val}

abbrev TerminalEntryUnselectedRemaining {a b : V} (data : TerminalBlockEntryChoice a b) :=
  {vertex : TerminalEntryRemainder (terminalEntryOfBlock data) // ¬ data.fst.val vertex.val.val}

def terminalEntryInnerRemainingLabels {a b : V} (data : TerminalBlockEntryChoice a b) :
    LabelIso (OrdinaryTwoMark data.snd.val (⟨b, data.fst.property.2⟩ : BlockLabel data.fst))
      (TerminalEntrySelectedRemaining data) where
  forward vertex := ⟨⟨⟨vertex.val.val,
    (fun same => data.fst.property.1 ((congrArg data.fst.val same).mp vertex.val.property)),
    (fun same => vertex.property.2 (Subtype.ext same))⟩,
    (fun same => vertex.property.1 (Subtype.ext (congrArg (fun value : OrdinaryTwoMark a b => value.val) same)))⟩, vertex.val.property⟩
  backward vertex := ⟨⟨vertex.val.val.val, vertex.property⟩,
    (fun same => vertex.val.property (Subtype.ext (congrArg (fun value : BlockLabel data.fst => value.val) same))),
    (fun same => vertex.val.val.property.2 (congrArg Subtype.val same))⟩
  left_inverse _ := Subtype.ext (Subtype.ext rfl)
  right_inverse _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))

def terminalEntryOuterRemainingLabels {a b : V} (data : TerminalBlockEntryChoice a b) :
    LabelIso {vertex : ComplementLabel data.fst // vertex ≠ complementRoot data.fst}
      (TerminalEntryUnselectedRemaining data) where
  forward vertex := ⟨⟨⟨vertex.val.val,
    (fun same => vertex.property (Subtype.ext same)),
    (fun same => vertex.val.property ((congrArg data.fst.val same).mpr data.fst.property.2))⟩,
    (fun same => vertex.val.property ((congrArg data.fst.val
      (congrArg (fun value : OrdinaryTwoMark a b => value.val) same)).mpr data.snd.val.property))⟩,
    vertex.val.property⟩
  backward vertex := ⟨⟨vertex.val.val.val, vertex.property⟩,
    (fun same => vertex.val.val.property.1 (congrArg Subtype.val same))⟩
  left_inverse _ := Subtype.ext (Subtype.ext rfl)
  right_inverse _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))

noncomputable def terminalEntryRemainingListing (vertices : FiniteListing V) {a b : V}
    (data : TerminalBlockEntryChoice a b) :
    FiniteListing (TerminalEntryRemainder (terminalEntryOfBlock data)) :=
  subtypeListing (ordinaryTwoMarkListing vertices a b) (fun vertex => vertex ≠ terminalEntryOfBlock data)

noncomputable def terminalEntrySelectedRemainingListing (vertices : FiniteListing V) {a b : V}
    (data : TerminalBlockEntryChoice a b) : FiniteListing (TerminalEntrySelectedRemaining data) :=
  subtypeListing (terminalEntryRemainingListing vertices data) (fun vertex => data.fst.val vertex.val.val)

noncomputable def terminalEntryUnselectedRemainingListing (vertices : FiniteListing V) {a b : V}
    (data : TerminalBlockEntryChoice a b) : FiniteListing (TerminalEntryUnselectedRemaining data) :=
  subtypeListing (terminalEntryRemainingListing vertices data) (fun vertex => ¬ data.fst.val vertex.val.val)

noncomputable def terminalEntryInnerMassWord (vertices : FiniteListing V) (mass : V → Nat) {a b : V}
    (data : TerminalBlockEntryChoice a b) : List Nat :=
  sortedMassList ((terminalEntrySelectedRemainingListing vertices data).elements.map
    (fun vertex => mass vertex.val.val.val))

noncomputable def terminalEntryTailMassWord (vertices : FiniteListing V) (mass : V → Nat) {a b : V}
    (data : TerminalBlockEntryChoice a b) : List Nat :=
  sortedMassList ((terminalEntryUnselectedRemainingListing vertices data).elements.map
    (fun vertex => mass vertex.val.val.val))

theorem terminal_entry_inner_mass_word (vertices : FiniteListing V) (mass : V → Nat) {a b : V}
    (data : TerminalBlockEntryChoice a b) :
    sortedMassList ((ordinaryTwoMarkListing (blockListing vertices data.fst)
      data.snd.val ⟨b, data.fst.property.2⟩).elements.map (fun vertex => mass vertex.val.val)) =
      terminalEntryInnerMassWord vertices mass data := by
  have perm := (label_iso_listing_permutation
    (ordinaryTwoMarkListing (blockListing vertices data.fst) data.snd.val ⟨b, data.fst.property.2⟩)
    (terminalEntrySelectedRemainingListing vertices data) (terminalEntryInnerRemainingLabels data)).map
      (fun vertex => mass vertex.val.val.val)
  rw [List.map_map] at perm
  exact sorted_mass_permutation_equal perm

theorem terminal_entry_tail_mass_word (vertices : FiniteListing V) (mass : V → Nat) {a b : V}
    (data : TerminalBlockEntryChoice a b) :
    sortedMassList ((subtypeListing (complementListing vertices data.fst)
      (fun vertex => vertex ≠ complementRoot data.fst)).elements.map (fun vertex => mass vertex.val.val)) =
      terminalEntryTailMassWord vertices mass data := by
  have perm := (label_iso_listing_permutation
    (subtypeListing (complementListing vertices data.fst) (fun vertex => vertex ≠ complementRoot data.fst))
    (terminalEntryUnselectedRemainingListing vertices data) (terminalEntryOuterRemainingLabels data)).map
      (fun vertex => mass vertex.val.val.val)
  rw [List.map_map] at perm
  exact sorted_mass_permutation_equal perm

end ReducibleFlow.Formal

