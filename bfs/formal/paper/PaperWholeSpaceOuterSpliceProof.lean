module
public import PaperWholeSpaceOuterSplice
public import PaperWholeSpaceListReleaseProof

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceOuterSplice
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperIndexedWordModel PaperWholeSpaceListRelease

theorem correct {width : Nat} (bits source fresh : Nat) (pre post : List Nat) (drop : Bool)
    (records : List Entry) (before : IndexedLinks.Heap Nat) (c : Cursor)
    (hm : Rep bits 0 (some 0) records before) (hc : Closed bits before)
    (hl : IndexedLinks.Rep before 0 (pre ++ source :: post))
    (ho : Owned bits 0 (0 :: (pre ++ source :: post)) records)
    (hw : 2*bits+3≤width) (hs : source<2^bits) (hf : fresh<2^bits)
    (hnew : fresh ∉ 0 :: (pre ++ source :: post)) :
    let out := meaning (program width bits source fresh drop) c records
    let after := heap before source fresh drop
    let order := pre ++ fresh :: (if drop then post else source :: post)
    (Rep bits 0 (some 0) out.records after ∧ Closed bits after) ∧
    IndexedLinks.Rep after 0 order ∧ Owned bits 0 (0 :: order) out.records ∧
    out.words = (if drop then 320 else 128) ∧ out.calls = (if drop then 11 else 5) := by
  have hrow := Nat.two_pow_pos bits
  let first := meaning (PaperIndexedWordProgram.insertBefore width bits 0 (some 0) source fresh) c records
  let inserted := IndexedLinks.insertBeforeState before source fresh
  have hfirst := PaperIndexedWordCompose.insert_correct bits 0 (some 0) records before source fresh c
    hm hc hw hrow hs hf
  have hwords : first.words = 64 := hfirst.2.2.1
  have hcalls : first.calls = 5 := hfirst.2.2.2
  have hinserted : IndexedLinks.Rep inserted 0 (pre ++ fresh :: source :: post) :=
    IndexedLinks.insert_rep before 0 fresh pre (source :: post) hl hnew
  have hOwned : Owned bits 0 (0 :: (pre ++ fresh :: source :: post)) first.records :=
    insert_owned bits 0 0 fresh (some 0) pre (source :: post) records before c hm hc hl ho hw hrow hs hf
  cases drop with
  | false =>
    change (Rep bits 0 (some 0) first.records inserted ∧ Closed bits inserted) ∧
      IndexedLinks.Rep inserted 0 (pre ++ fresh :: source :: post) ∧
      Owned bits 0 (0 :: (pre ++ fresh :: source :: post)) first.records ∧
      first.words + 64 = 128 ∧ first.calls = 5
    exact ⟨⟨hfirst.1, hfirst.2.1⟩, hinserted, hOwned, congrArg (· + 64) hwords, hcalls⟩
  | true =>
    have hbefore : IndexedLinks.Rep inserted 0 ((pre ++ [fresh]) ++ source :: post) := by
      simpa only [List.append_assoc, List.singleton_append] using hinserted
    have hownBefore : Owned bits 0 (0 :: ((pre ++ [fresh]) ++ source :: post)) first.records := by
      simpa only [List.append_assoc, List.singleton_append] using hOwned
    have hlast := retire_correct bits 0 0 source (some 0) (pre ++ [fresh]) post first.records inserted
      first.cursor hfirst.1 hfirst.2.1 hbefore hownBefore hw hrow hs hrow
    simp only [program, ite_true, meaning_charge, meaning_bind]
    let last := meaning (retire width bits 0 (some 0) source) first.cursor first.records
    let final := clearFields (IndexedLinks.unlinkState inserted source) (some 0) source
    change (Rep bits 0 (some 0) last.records final ∧ Closed bits final) ∧
      IndexedLinks.Rep final 0 (pre ++ fresh :: post) ∧
      Owned bits 0 (0 :: (pre ++ fresh :: post)) last.records ∧
      first.words + last.words + 64 = 320 ∧ first.calls + last.calls = 11
    refine ⟨hlast.1, ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using hlast.2.1
    · simpa only [List.append_assoc, List.singleton_append] using hlast.2.2.1
    · have h : last.words = 192 := hlast.2.2.2.1
      rw [hwords, h]
    · have h : last.calls = 6 := hlast.2.2.2.2
      rw [hcalls, h]

-- This projection counts keys in the outer row of the actual records.
-- It is proof data, and the list operations never execute the filter.
def OuterKey (bits q : Nat) : Prop :=
  ∃ back slot, slot<2^bits ∧ q = PaperWordKeys.pack bits (tag back) 0 slot

noncomputable def outerKeys (bits : Nat) (records : List Entry) : List Nat :=
  (records.map Prod.fst).filter (fun q => @decide (OuterKey bits q) (Classical.propDecidable _))

theorem contains_outer_keys (bits : Nat) (live : List Nat) (records : List Entry)
    (h : Owned bits 0 live records) (hn : (records.map Prod.fst).Nodup) :
    (outerKeys bits records).length ≤ 2 * live.length := by
  classical
  unfold outerKeys
  apply keys_bound bits 0 live _ records h (hn.filter _)
  intro q hq
  obtain ⟨hkey, hset⟩ := List.mem_filter.mp hq
  obtain ⟨back, slot, hs, he⟩ := @of_decide_eq_true (OuterKey bits q) (Classical.propDecidable _) hset
  exact ⟨back, slot, hs, he, fun none => (PaperRowLookup.none_iff records q).mp none hkey⟩

theorem splice_outer_space {width : Nat} (bits source fresh : Nat) (pre post : List Nat) (drop : Bool)
    (records : List Entry) (before : IndexedLinks.Heap Nat) (c : Cursor)
    (hm : Rep bits 0 (some 0) records before) (hc : Closed bits before)
    (hl : IndexedLinks.Rep before 0 (pre ++ source :: post))
    (ho : Owned bits 0 (0 :: (pre ++ source :: post)) records)
    (hwf : PaperHashHistory.WellFormed width records)
    (hw : 2*bits+3≤width) (hs : source<2^bits) (hf : fresh<2^bits)
    (hnew : fresh ∉ 0 :: (pre ++ source :: post)) :
    let inserted := meaning (PaperIndexedWordProgram.insertBefore width bits 0 (some 0) source fresh) c records
    let out := meaning (program width bits source fresh drop) c records
    (outerKeys bits inserted.records).length ≤ 2 * (0 :: (pre ++ fresh :: source :: post)).length ∧
      (outerKeys bits out.records).length ≤ 2 * (0 :: (pre ++ fresh :: (if drop then post else source :: post))).length := by
  let first := PaperIndexedWordProgram.insertBefore width bits 0 (some 0) source fresh
  have hInserted := insert_owned bits 0 0 fresh (some 0) pre (source :: post) records before c
    hm hc hl ho hw (Nat.two_pow_pos bits) hs hf
  have hOut := correct bits source fresh pre post drop records before c hm hc hl ho hw hs hf hnew
  exact ⟨contains_outer_keys bits _ _ hInserted (meaning_wellFormed first c records hwf).1,
    contains_outer_keys bits _ _ hOut.2.2.1 (meaning_wellFormed (program width bits source fresh drop) c records hwf).1⟩

end DynamicLexBFS.PaperWholeSpaceOuterSplice
