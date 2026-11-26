module
public import PaperWholeSpaceRequestPeak

@[expose] public section

/-! Simultaneous resident and resizing dictionary storage of the same bank
program, bounded by occupied keys rather than by the number of requests. -/
namespace DynamicLexBFS.PaperWholeSpaceRequestStates
open PaperBankProgram PaperAffineHash PaperWholeSpaceBank PaperCertificateSpaceModel

theorem replace_own (records : Records) (bank : Bank) : put records bank (records bank) = records := by
  funext j
  by_cases same : j=bank
  · subst j; simp only [put,ite_true]
  · simp only [put,ite_eq_right same]

theorem bank_peak {width : Nat} {α : Type} (hw : 2 ≤ width) (seed : Seed width)
    (program : Program width α) (stores : Stores) (records : Records) (cursors : Cursors)
    (model : Models seed stores records cursors)
    (room : Room width records (meaning program records cursors).calls)
    (keys : Nat) (keyRoom : keys < 2^(width-2))
    (bounded : Across (fun rs => ∀ bank, (rs bank).length ≤ keys) program records cursors) :
    ∀ point, point ∈ points seed program stores → point ≤ 148 * (keys+1) := by
  induction program generalizing stores records cursors with
  | halt answer words =>
    intro point member
    change point ∈ [resident stores] at member
    rw [List.mem_singleton.mp member]
    have bound := PaperWholeSpaceBankBound.resident_bound seed stores records cursors hw model room keys bounded
    omega
  | @call β bank client words next ih =>
    let first := PaperRequestProgram.meaning client (cursors bank) (records bank)
    let nr := put records bank first.records
    let nc := put cursors bank first.cursor
    let tail := meaning (next first.answer) nr nc
    let actual := PaperRequestProgram.run seed client (stores bank)
    let returned := put stores bank actual.value.2
    have budget (key : Bank) :
        (records key).length + (first.calls + tail.calls + 1) < 2^(width-2) := room key
    have margin : (records bank).length + first.calls < 2^(width-2) := by
      have h := budget bank
      omega
    have nativeMargin : (records bank).length +
        (PaperRequestProgram.meaning client (stores bank).cursor (records bank)).calls < 2^(width-2) := by
      rw [(model bank).2]
      exact margin
    have checked := PaperRequestCorrect.loop_correct hw seed client ⟨stores bank,0,0⟩
      (records bank) (model bank).1 nativeMargin
    change PaperLinearDictionary.Model seed actual.value.2
        (PaperRequestProgram.meaning client (stores bank).cursor (records bank)).records ∧
      actual.value.1 = (PaperRequestProgram.meaning client (stores bank).cursor (records bank)).answer ∧
      actual.value.2.cursor = (PaperRequestProgram.meaning client (stores bank).cursor (records bank)).cursor at checked
    rw [(model bank).2] at checked
    have afterModel : Models seed returned nr nc := by
      intro key
      by_cases same : key = bank
      · subst key
        simpa only [returned,nr,nc,put,ite_true] using And.intro checked.1 checked.2.2
      · simpa only [returned,nr,nc,put,ite_eq_right same] using model key
    have growth : first.records.length ≤ (records bank).length + first.calls :=
      PaperTreeWordState.client_growth client (cursors bank) (records bank) (model bank).1.words
    have afterRoom : Room width nr tail.calls := by
      intro key
      have h := budget key
      by_cases same : key = bank
      · subst key
        change (if bank=bank then first.records else records bank).length + tail.calls < _
        rw [ite_eq_left rfl]
        omega
      · change (if key=bank then first.records else records key).length + tail.calls < _
        rw [ite_eq_right same]
        omega
    have occupied := current _ client (cursors bank) (records bank) bounded.1
    rw [replace_own] at occupied
    have oldRoom : Room width records 0 := by
      intro key
      have bound := occupied key
      change (records key).length + 0 < _
      omega
    have residentBound := PaperWholeSpaceBankBound.resident_bound seed stores records cursors hw model oldRoom keys occupied
    have clientBound := monotone (fun live => ∀ j, ((put records bank live) j).length ≤ keys)
      (fun live => live.length ≤ keys) client (cursors bank) (records bank)
      (fun live allowed => by simpa only [put,ite_true] using allowed bank) bounded.1
    rw [←(model bank).2] at clientBound
    intro point member
    change point ∈ (PaperWholeSpaceDictionary.programPoints seed client (stores bank)).map
      (resident stores + ·) ++ points seed (next actual.value.1) returned at member
    rcases List.mem_append.mp member with firstPoint | laterPoint
    · obtain ⟨words,inside,rfl⟩ := List.mem_map.mp firstPoint
      have used := client_peak hw seed client (stores bank) (records bank) (model bank).1 keys keyRoom clientBound words inside
      omega
    · rw [checked.2.1] at laterPoint
      exact ih first.answer returned nr nc afterModel afterRoom bounded.2 point laterPoint

end DynamicLexBFS.PaperWholeSpaceRequestStates
