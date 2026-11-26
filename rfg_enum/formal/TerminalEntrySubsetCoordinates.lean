module
public import TerminalMassClassTransport

@[expose] public section

/-! The actual nonflat terminal's two coordinate systems: a canonical
block with an entry other than b, and an original ordinary entry with a
subset of the remaining ORIGINAL positions. These inverse maps retain
equal-mass labels separately; no histogram multiplicity is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev TerminalBlockEntryChoice (a b : V) :=
  Σ block : TerminalBlock V a b, {entry : BlockLabel block // entry.val ≠ b}

abbrev TerminalEntryRemainder {a b : V} (entry : OrdinaryTwoMark a b) :=
  {vertex : OrdinaryTwoMark a b // vertex ≠ entry}

abbrev TerminalEntrySubsetChoice (a b : V) :=
  Σ entry : OrdinaryTwoMark a b, TerminalEntryRemainder entry → Prop

def terminalEntryOfBlock {a b : V} (data : TerminalBlockEntryChoice a b) : OrdinaryTwoMark a b :=
  ⟨data.snd.val.val,
    fun same => data.fst.property.1 ((congrArg data.fst.val same).mp data.snd.val.property), data.snd.property⟩

def terminalBlockEntryToSubset {a b : V} (data : TerminalBlockEntryChoice a b) :
    TerminalEntrySubsetChoice a b :=
  ⟨terminalEntryOfBlock data, fun vertex => data.fst.val vertex.val.val⟩

def terminalEntrySubsetBlock {a b : V} (different : a ≠ b) (data : TerminalEntrySubsetChoice a b) :
    TerminalBlock V a b :=
  ⟨fun vertex => vertex = b ∨ vertex = data.fst.val ∨
    ∃ other : TerminalEntryRemainder data.fst, other.val.val = vertex ∧ data.snd other,
    (by
      rintro (atB | atEntry | ⟨other, atOther, _⟩)
      · exact different atB
      · exact data.fst.property.1 atEntry.symm
      · exact other.val.property.1 atOther), Or.inl rfl⟩

def terminalEntrySubsetToBlock {a b : V} (different : a ≠ b) (data : TerminalEntrySubsetChoice a b) :
    TerminalBlockEntryChoice a b :=
  ⟨terminalEntrySubsetBlock different data, ⟨⟨data.fst.val, Or.inr (Or.inl rfl)⟩, data.fst.property.2⟩⟩

theorem terminal_entry_subset_block_roundtrip {a b : V} (different : a ≠ b)
    (data : TerminalBlockEntryChoice a b) :
    terminalEntrySubsetBlock different (terminalBlockEntryToSubset data) = data.fst := by
  apply Subtype.ext
  funext vertex
  apply propext
  constructor
  · rintro (atB | atEntry | ⟨other, same, selected⟩)
    · exact atB ▸ data.fst.property.2
    · exact atEntry ▸ data.snd.val.property
    · exact same ▸ selected
  · intro selected
    classical
    by_cases atB : vertex = b
    · exact Or.inl atB
    · by_cases atEntry : vertex = data.snd.val.val
      · exact Or.inr (Or.inl atEntry)
      · let ordinary : OrdinaryTwoMark a b := ⟨vertex,
          fun atA => data.fst.property.1 (atA ▸ selected), atB⟩
        let other : TerminalEntryRemainder (terminalEntryOfBlock data) :=
          ⟨ordinary, fun same => atEntry (congrArg Subtype.val same)⟩
        exact Or.inr (Or.inr ⟨other, rfl, selected⟩)

theorem terminal_entry_subset_block_data_roundtrip {a b : V} (different : a ≠ b)
    (data : TerminalBlockEntryChoice a b) :
    terminalEntrySubsetToBlock different (terminalBlockEntryToSubset data) = data := by
  have ext : ∀ first second : TerminalBlockEntryChoice a b,
      first.fst = second.fst → first.snd.val.val = second.snd.val.val → first = second := by
    rintro ⟨block, entry⟩ ⟨other, next⟩ blocks values
    cases blocks
    have same : entry = next := Subtype.ext (Subtype.ext values)
    cases same
    rfl
  exact ext _ _ (terminal_entry_subset_block_roundtrip different data) rfl

theorem terminal_block_entry_subset_roundtrip {a b : V} (different : a ≠ b)
    (data : TerminalEntrySubsetChoice a b) :
    terminalBlockEntryToSubset (terminalEntrySubsetToBlock different data) = data := by
  rcases data with ⟨entry, selected⟩
  have first : terminalEntryOfBlock (terminalEntrySubsetToBlock different ⟨entry, selected⟩) = entry := Subtype.ext rfl
  apply Sigma.ext first
  apply heq_of_eq
  funext other
  apply propext
  change (other.val.val = b ∨ other.val.val = entry.val ∨
    ∃ next : TerminalEntryRemainder entry, next.val.val = other.val.val ∧ selected next) ↔ selected other
  constructor
  · rintro (atB | atEntry | ⟨next, same, retained⟩)
    · exact False.elim (other.val.property.2 atB)
    · exact False.elim (other.property (Subtype.ext atEntry))
    · have identical : next = other := Subtype.ext (Subtype.ext same)
      exact identical ▸ retained
  · intro retained
    exact Or.inr (Or.inr ⟨other, rfl, retained⟩)

def terminalEntrySubsetLabels {a b : V} (different : a ≠ b) :
    LabelIso (TerminalBlockEntryChoice a b) (TerminalEntrySubsetChoice a b) :=
  ⟨terminalBlockEntryToSubset, terminalEntrySubsetToBlock different,
    terminal_entry_subset_block_data_roundtrip different,
    terminal_block_entry_subset_roundtrip different⟩

noncomputable def terminalBlockEntryChoiceListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (TerminalBlockEntryChoice a b) :=
  sigmaListing (terminalBlockListing vertices a b)
    (fun block => subtypeListing (blockListing vertices block) (fun entry => entry.val ≠ b))

noncomputable def terminalEntrySubsetChoiceListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (TerminalEntrySubsetChoice a b) :=
  sigmaListing (ordinaryTwoMarkListing vertices a b) (fun entry =>
    predicateListing (subtypeListing (ordinaryTwoMarkListing vertices a b) (fun vertex => vertex ≠ entry)).elements
      (subtypeListing (ordinaryTwoMarkListing vertices a b) (fun vertex => vertex ≠ entry)).complete)

theorem terminal_block_entry_subset_whole_sum (vertices : FiniteListing V) (a b : V)
    (different : a ≠ b) (value : TerminalBlockEntryChoice a b → Nat) :
    ((terminalBlockEntryChoiceListing vertices a b).elements.map value).sum =
      ((terminalEntrySubsetChoiceListing vertices a b).elements.map
        (fun data => value (terminalEntrySubsetToBlock different data))).sum := by
  apply weighted_sum_relabel _ _ (terminalEntrySubsetLabels different)
  intro data
  exact congrArg value (terminal_entry_subset_block_data_roundtrip different data).symm

end ReducibleFlow.Formal

