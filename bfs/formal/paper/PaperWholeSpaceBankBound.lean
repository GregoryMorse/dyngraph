module
public import PaperWholeSpaceBank

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Include the resident words of all
four banks during actual request execution. No later occupancy is assumed. -/
namespace DynamicLexBFS.PaperWholeSpaceBankBound
open PaperBankProgram PaperAffineHash PaperWholeSpaceBank PaperCertificateSpaceModel

theorem resident_bound {width : Nat} (seed : Seed width) (stores : Stores)
    (records : Records) (cursors : Cursors) (hw : 2 ≤ width)
    (model : Models seed stores records cursors) (room : Room width records 0)
    (keys : Nat) (occupancy : ∀ bank, (records bank).length ≤ keys) :
    resident stores ≤ 20 * (keys + 1) := by
  have one (bank : Bank) : dictionaryWords (stores bank) ≤ 5 * (keys + 1) := by
    have margin := room bank
    have bits := PaperLinearDictionary.room_bits seed (stores bank) (records bank)
      (model bank).1 hw (by omega)
    have words := (PaperCertificateSpaceDictionary.bound seed (stores bank)
      (records bank) (model bank).1 (by omega)).1
    have count := occupancy bank
    omega
  unfold resident
  have certificate := one .certificate
  have done := one .done
  have outgoing := one .outgoing
  have incoming := one .incoming
  omega

theorem bound {width : Nat} {α : Type} (hw : 2 ≤ width) (seed : Seed width)
    (program : Program width α) (stores : Stores) (records : Records) (cursors : Cursors)
    (model : Models seed stores records cursors)
    (room : Room width records (meaning program records cursors).calls)
    (keys : Nat) (occupancy : ∀ bank, (records bank).length ≤ keys) :
    ∀ point, point ∈ points seed program stores →
      point ≤ 148 * (keys + (meaning program records cursors).calls + 1) := by
  induction program generalizing stores records cursors keys with
  | halt answer words =>
    intro point member
    have same := List.mem_singleton.mp member
    subst point
    have current := resident_bound seed stores records cursors hw model room keys occupancy
    simp only [meaning]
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
      have current := budget bank
      omega
    have nativeMargin : (records bank).length +
        (PaperRequestProgram.meaning client (stores bank).cursor (records bank)).calls < 2^(width-2) := by
      rw [(model bank).2]
      exact margin
    have oldRoom : Room width records 0 := by
      intro key
      have current := budget key
      change (records key).length + 0 < 2^(width-2)
      omega
    have checked := PaperRequestCorrect.loop_correct hw seed client ⟨stores bank,0,0⟩
      (records bank) (model bank).1 nativeMargin
    change PaperLinearDictionary.Model seed actual.value.2
        (PaperRequestProgram.meaning client (stores bank).cursor (records bank)).records ∧
      actual.value.1 = (PaperRequestProgram.meaning client (stores bank).cursor (records bank)).answer ∧
      actual.value.2.cursor = (PaperRequestProgram.meaning client (stores bank).cursor (records bank)).cursor at checked
    rw [(model bank).2] at checked
    have answer : actual.value.1 = first.answer := checked.2.1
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
      have current := budget key
      by_cases same : key = bank
      · subst key
        change (if bank=bank then first.records else records bank).length + tail.calls < _
        rw [ite_eq_left rfl]
        omega
      · change (if key=bank then first.records else records key).length + tail.calls < _
        rw [ite_eq_right same]
        omega
    have afterOccupancy : ∀ key, (nr key).length ≤ keys + first.calls := by
      intro key
      have current := occupancy key
      by_cases same : key = bank
      · subst key
        have count := occupancy bank
        simp only [nr,put,ite_true]
        omega
      · simp only [nr,put,ite_eq_right same]
        omega
    have following := ih first.answer returned nr nc afterModel afterRoom
      (keys + first.calls) afterOccupancy
    have active := PaperWholeSpaceDictionaryProgram.program_bound hw seed client (stores bank)
      (records bank) (model bank).1 nativeMargin
    rw [(model bank).2] at active
    have oldWords := resident_bound seed stores records cursors hw model oldRoom keys occupancy
    intro point member
    change point ∈ (PaperWholeSpaceDictionary.programPoints seed client (stores bank)).map
      (resident stores + ·) ++ points seed (next actual.value.1) returned at member
    change point ≤ 148 * (keys + (first.calls + tail.calls + 1) + 1)
    rcases List.mem_append.mp member with step | rest
    · obtain ⟨words, inside, rfl⟩ := List.mem_map.mp step
      have used := active words inside
      change words ≤ 128 * ((records bank).length + first.calls + 1) at used
      have count := occupancy bank
      omega
    · rw [answer] at rest
      have used := following point rest
      change point ≤ 148 * (keys + first.calls + tail.calls + 1) at used
      omega

end DynamicLexBFS.PaperWholeSpaceBankBound
