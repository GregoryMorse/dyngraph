module
public import PaperWholeSpaceGroupingPeak
public import PaperWholeSpaceFieldSupport

@[expose] public section

/-! LEX:extra:cache and S04.space. The two scratch key families are
disjoint from the stored certificate, outer links and member fields. -/
namespace DynamicLexBFS.PaperWholeSpaceScratch
open PaperHashBuckets PaperWordKeys PaperIndexedWordFrame

def Keys (bits q : Nat) : Prop := Region bits 3 0 q ∨ Region bits 8 0 q

def Empty (bits : Nat) (records : List Entry) : Prop :=
  PaperPositionWordModel.Rep bits records (fun _ => none) ∧
    PaperWholeSpaceGroupingTrace.NoHeads bits records

theorem empty (bits : Nat) : Empty bits [] :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem transport (bits : Nat) (before after : List Entry) (h : Empty bits before) (frame : Keeps (Keys bits) before after) :
    Empty bits after :=
  ⟨fun v hv => (frame _ (Or.inl ⟨v,hv,rfl⟩)).trans (h.1 v hv),
   fun v hv => (frame _ (Or.inr ⟨v,hv,rfl⟩)).trans (h.2 v hv)⟩

theorem avoids_links (bits row : Nat) (hr : row<2^bits) : Avoids bits row (Keys bits) := by
  intro back address ha h
  rcases h with h | h
  · exact region_avoids bits row 3 0 hr (Nat.two_pow_pos bits) (Or.inr ⟨by decide,by decide⟩) back address ha h
  · exact region_avoids bits row 8 0 hr (Nat.two_pow_pos bits) (Or.inr ⟨by decide,by decide⟩) back address ha h

theorem off_fields (bits q : Nat) (size : 7<2^bits) (scratchKey : Keys bits q) :
    PaperWholeSpaceFieldSupport.OffFields bits q := by
  rintro ⟨owner,field,ownerBound,fieldBound,same⟩
  have hf : field<2^bits := by omega
  rcases scratchKey with ⟨v,hv,e⟩ | ⟨v,hv,e⟩
  · exact pack_tag_ne bits 3 0 v 7 owner field (Nat.two_pow_pos bits) hv ownerBound hf (by decide) (e.symm.trans same)
  · exact pack_tag_ne bits 8 0 v 7 owner field (Nat.two_pow_pos bits) hv ownerBound hf (by decide) (e.symm.trans same)

end DynamicLexBFS.PaperWholeSpaceScratch
