module
public import PaperWholeSpaceCertificateKeys
public import PaperWholeSpaceCertificateEdits
public import PaperWholeSpaceGroupingTrace

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. The existing per-request
grouping trace identifies all touched keys. All belong to the same
scratch family, including the entries erased at the end. -/
namespace DynamicLexBFS.PaperWholeSpaceEntry
open PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperWholeSpaceGroupingTrace PaperWholeSpaceRequestStates

theorem group_domain {width : Nat} (bits : Nat) (pairs : List (Nat × Nat)) (records : List Entry)
    (c : Cursor) (hw : 2*bits+4≤width) (fit : ∀ pair∈pairs,pair.2<2^bits) :
    CertificateFrame bits records (meaning (PaperGroupingWord.group width bits pairs) c records).records := by
  let client := PaperGroupingWord.group width bits pairs
  have observed := group_trace (width:=width) bits pairs records c hw fit
  have preserved := returned _ client c records observed
  intro key unknown
  apply preserved key
  intro address member eq
  obtain ⟨pair,present,rfl⟩ := List.mem_map.mp member
  exact unknown (Or.inr (Or.inr ⟨pair.2,fit pair present,eq⟩))

end DynamicLexBFS.PaperWholeSpaceEntry
