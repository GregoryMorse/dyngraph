module
public import PaperWholeSpaceGroupingTrace

@[expose] public section

/-! S04.space. The occupied-key bound follows the grouping requests.
When the caller starts with no temporary heads, the paid reset restores
all dictionary lookups. Private arena space is accounted for separately. -/
namespace DynamicLexBFS.PaperWholeSpaceGroupingTrace
open PaperHashBuckets PaperHashChain PaperWordKeys PaperLinearCursor PaperAffineHash
open PaperRequestProgram PaperWholeSpaceRequestStates PaperIndexedWordFrame

def NoHeads (bits : Nat) (records : List Entry) : Prop :=
  ∀ k,k<2^bits → lookup records (pack bits 8 0 k)=none

theorem kept_count {width : Nat} (bits : Nat) (keys : List Nat) (before now : List Entry)
    (kept : Keeps (Outside bits keys) before now) (wf : PaperHashHistory.WellFormed width now) :
    now.length≤before.length+keys.length := by
  have sub : now.map Prod.fst ⊆ before.map Prod.fst ++ keys.map (pack bits 8 0) := by
    intro q present
    by_cases outside : Outside bits keys q
    · apply List.mem_append_left
      apply Classical.byContradiction
      intro missing
      have gone := (PaperRowLookup.none_iff before q).mpr missing
      have preserved := (kept q outside).trans gone
      exact (PaperRowLookup.none_iff now q).mp preserved present
    · have belongs : ∃ k ∈ keys, q=pack bits 8 0 k := by
        apply Classical.byContradiction
        intro absent
        apply outside
        intro k hk equal
        exact absent ⟨k,hk,equal⟩
      obtain ⟨k,hk,rfl⟩ := belongs
      exact List.mem_append_right _ (List.mem_map.mpr ⟨k,hk,rfl⟩)
  simpa only [List.length_map,List.length_append] using List.Nodup.length_le_of_subset wf.1 sub

theorem trace_count {width : Nat} {α : Type} (bits : Nat) (keys : List Nat) (before records : List Entry)
    (program : Program width α) (c : Cursor) (wf : PaperHashHistory.WellFormed width records)
    (trace : Throughout (Keeps (Outside bits keys) before) program c records) :
    Throughout (fun live => live.length≤before.length+keys.length) program c records := by
  induction program generalizing records c with
  | halt => exact kept_count bits keys before records trace wf
  | ask action words next ih =>
    exact ⟨kept_count bits keys before records trace.1 wf,ih (PaperHashChain.reply records action) _ _
      (PaperHashHistory.after_wellFormed records action wf) trace.2⟩

theorem group_dictionary_peak {width : Nat} (bits : Nat) (xs : List (Nat × Nat))
    (records : List Entry) (seed : Seed width) (store : PaperLinearDictionary.State)
    (model : PaperLinearDictionary.Model seed store records) (hw : 2*bits+4≤width)
    (domain : ∀ z ∈ xs,z.2<2^bits) (room : records.length+xs.length<2^(width-2)) :
    ∀ point, point ∈ PaperWholeSpaceDictionary.programPoints seed (PaperGroupingWord.group width bits xs) store →
      point≤128*(records.length+xs.length+1) := by
  let program := PaperGroupingWord.group width bits xs
  have observed := group_trace (width:=width) bits xs records store.cursor hw domain
  have count : Throughout (fun live => live.length≤records.length+xs.length) program store.cursor records := by
    simpa only [List.length_map,program] using
      trace_count bits (xs.map Prod.snd) records records program store.cursor model.words observed
  exact client_peak (by omega) seed program store records model _ room count

theorem group_restores {width : Nat} (bits : Nat) (xs : List (Nat × Nat)) (records : List Entry)
    (c : Cursor) (hw : 2*bits+4≤width) (domain : ∀ z ∈ xs,z.2<2^bits ∧ z.1<2^bits)
    (length : xs.length<2^bits) (empty : NoHeads bits records) :
    ∀ q,lookup (meaning (PaperGroupingWord.group width bits xs) c records).records q=lookup records q := by
  let program := PaperGroupingWord.group width bits xs
  have trace := group_trace (width:=width) bits xs records c hw (fun z hz => (domain z hz).1)
  have kept := returned _ program c records trace
  intro q
  by_cases outside : Outside bits (xs.map Prod.snd) q
  · exact kept q outside
  · have touched : ∃ k ∈ xs.map Prod.snd, q=pack bits 8 0 k := by
      apply Classical.byContradiction
      intro absent
      apply outside
      intro k hk same
      exact absent ⟨k,hk,same⟩
    obtain ⟨k,hk,rfl⟩ := touched
    have bounded : k<2^bits := by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hk
      exact (domain z hz).1
    exact ((PaperGroupingWord.group_correct (width:=width) bits xs records c hw domain length).2.2.2.2 k hk).trans
      (empty k bounded).symm

end DynamicLexBFS.PaperWholeSpaceGroupingTrace
