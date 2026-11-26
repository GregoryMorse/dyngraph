module
public import SelfcoreChainEntryCounts

@[expose] public section

/-! Complete finite independent chain-frame population. All ordinary
allocations and designated entries are counted; empty pools contribute zero. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

abbrev SelfcoreChainFatTag (h m : V) (depth : Nat) :=
  {tag : SelfcoreChainOrdinary h m → Fin (depth + 2) // ∃ a, tag a = ⟨depth + 1, by omega⟩}

abbrev SelfcoreChainTaggedEntries (h m : V) (depth : Nat) (markEntry : Bool) :=
  Sigma (fun tag : SelfcoreChainFatTag h m depth =>
    ∀ i : Fin (depth + 1), SelfcoreChainEntryChoice h m markEntry tag.val i)

noncomputable def selfcoreChainTaggedLabels (h m : V) (depth : Nat) (markEntry : Bool) :
    LabelIso (SelfcoreChainLabelCode h m depth markEntry) (SelfcoreChainTaggedEntries h m depth markEntry) where
  forward := fun code => ⟨⟨code.tag, code.terminalFat⟩, code.choices⟩
  backward := fun code => ⟨code.fst.val, code.snd, code.fst.property⟩
  left_inverse := by intro code; cases code; rfl
  right_inverse := by rintro ⟨⟨tag, fat⟩, choices⟩; rfl

noncomputable def selfcoreChainFatTags (vertices : FiniteListing V) (h m : V) (depth : Nat) :
    FiniteListing (SelfcoreChainFatTag h m depth) :=
  subtypeListing (generalPiListing (selfcoreChainOrdinaryListing vertices h m) (fun _ => finListing (depth + 2))) _

noncomputable def selfcoreChainTaggedListing (vertices : FiniteListing V) (h m : V) (depth : Nat) (markEntry : Bool) :
    FiniteListing (SelfcoreChainTaggedEntries h m depth markEntry) :=
  sigmaListing (selfcoreChainFatTags vertices h m depth) (fun tag =>
    generalPiListing (finListing (depth + 1)) (selfcoreChainEntryListing vertices h m markEntry tag.val))

noncomputable def selfcoreChainCodeListing (vertices : FiniteListing V) (h m : V) (depth : Nat) (markEntry : Bool) :
    FiniteListing (SelfcoreChainLabelCode h m depth markEntry) :=
  listingViaLabels (selfcoreChainTaggedLabels h m depth markEntry) (selfcoreChainTaggedListing vertices h m depth markEntry)

noncomputable def selfcoreChainFrameListing (vertices : FiniteListing V) {h m : V} (different : m ≠ h)
    (depth : Nat) (markEntry : Bool) : FiniteListing (SelfcoreChainLabelFrame h m depth markEntry) :=
  listingViaLabels (selfcoreChainLabelIso different depth markEntry) (selfcoreChainCodeListing vertices h m depth markEntry)

/-- Whole label-frame count, with every literal pool assignment and every
entry choice. The forced terminal mark contributes one; empty intermediate
or single-mark terminal entry pools give zero without a default witness. -/
theorem selfcore_chain_whole_label_frame_count (vertices : FiniteListing V) {h m : V} (different : m ≠ h)
    (depth : Nat) (markEntry : Bool) :
    finiteCardinality ⟨selfcoreChainFrameListing vertices different depth markEntry⟩ =
      ((selfcoreChainFatTags vertices h m depth).elements.map (fun tag =>
        ((finListing (depth + 1)).elements.map (fun i =>
          if i.val = depth ∧ markEntry = true then 1 else
            (tagFiberListing (selfcoreChainOrdinaryListing vertices h m) tag.val i.succ).elements.length)).prod)).sum := by
  let code := selfcoreChainCodeListing vertices h m depth markEntry
  let tagged := selfcoreChainTaggedListing vertices h m depth markEntry
  let labels := selfcoreChainLabelIso different depth markEntry
  let tags := selfcoreChainTaggedLabels h m depth markEntry
  have first := cardinality_bijection ⟨selfcoreChainFrameListing vertices different depth markEntry⟩ ⟨code⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have second := cardinality_bijection ⟨code⟩ ⟨tagged⟩ tags.forward tags.backward tags.left_inverse tags.right_inverse
  rw [first, second, cardinality_sigma (selfcoreChainFatTags vertices h m depth)
    (fun tag => ⟨generalPiListing (finListing (depth + 1)) (selfcoreChainEntryListing vertices h m markEntry tag.val)⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro tag _
  rw [cardinality_pi_general (finListing (depth + 1))
    (fun i => ⟨selfcoreChainEntryListing vertices h m markEntry tag.val i⟩)]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  exact selfcore_chain_entry_count vertices h m markEntry tag.val i

end ReducibleFlow.Formal

