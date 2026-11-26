module
public import PaperWholeSpaceRequestStates
public import PaperWholeSpaceBankBound

@[expose] public section

/-! S04.space. The live entry bound follows the actual replies and includes
each request boundary. The checked per-request law covers points inside
requests, including incremental resize. A client can delete and reuse
entries arbitrarily often without accumulating a space charge. -/
namespace DynamicLexBFS.PaperWholeSpaceRequestStates
open PaperHashBuckets PaperHashChain PaperAffineHash PaperLinearCursor
open PaperLinearDictionary

theorem current {width : Nat} {α : Type} (ok : List Entry → Prop)
    (program : PaperRequestProgram.Program width α) (c : Cursor) (records : List Entry)
    (h : Throughout ok program c records) : ok records := by
  cases program with
  | halt => exact h
  | ask => exact h.1

theorem returned {width : Nat} {α : Type} (ok : List Entry → Prop)
    (program : PaperRequestProgram.Program width α) (c : Cursor) (records : List Entry)
    (h : Throughout ok program c records) :
    ok (PaperRequestProgram.meaning program c records).records := by
  induction program generalizing c records with
  | halt => exact h
  | ask action words next ih => exact ih (reply records action) _ _ h.2

theorem charge_iff {width : Nat} {α : Type} (ok : List Entry → Prop) (words : Nat)
    (program : PaperRequestProgram.Program width α) (c : Cursor) (records : List Entry) :
    Throughout ok (PaperRequestBind.charge words program) c records ↔ Throughout ok program c records := by
  cases program <;> rfl

theorem bind_iff {width : Nat} {α β : Type} (ok : List Entry → Prop)
    (program : PaperRequestProgram.Program width α) (next : α → PaperRequestProgram.Program width β)
    (c : Cursor) (records : List Entry) :
    Throughout ok (PaperRequestBind.bind program next) c records ↔
      let out := PaperRequestProgram.meaning program c records
      Throughout ok program c records ∧ Throughout ok (next out.answer) out.cursor out.records := by
  induction program generalizing c records with
  | halt answer words =>
    change Throughout ok (PaperRequestBind.charge words (next answer)) c records ↔
      ok records ∧ Throughout ok (next answer) c records
    rw [charge_iff]
    exact ⟨fun h => ⟨current ok (next answer) c records h,h⟩, And.right⟩
  | ask action words first ih =>
    simp only [PaperRequestBind.bind, Throughout, PaperRequestProgram.meaning]
    rw [ih (reply records action)]
    exact and_assoc.symm

theorem monotone {width : Nat} {α : Type} (ok good : List Entry → Prop)
    (program : PaperRequestProgram.Program width α) (c : Cursor) (records : List Entry)
    (implies : ∀ row, ok row → good row) (h : Throughout ok program c records) :
    Throughout good program c records := by
  induction program generalizing c records with
  | halt => exact implies records h
  | ask action words first ih => exact ⟨implies records h.1,ih (reply records action) _ _ h.2⟩

theorem client_peak {width : Nat} {α : Type} (hw : 2≤width) (seed : Seed width)
    (program : PaperRequestProgram.Program width α) (state : State) (records : List Entry)
    (model : Model seed state records) (keys : Nat) (room : keys < 2^(width-2))
    (bounded : Throughout (fun rs => rs.length ≤ keys) program state.cursor records) :
    ∀ point, point ∈ PaperWholeSpaceDictionary.programPoints seed program state →
      point ≤ 128 * (keys + 1) := by
  induction program generalizing state records with
  | halt answer words =>
    have occupied : records.length ≤ keys := bounded
    have bits := room_bits seed state records model hw (by omega)
    have resident := (PaperCertificateSpaceDictionary.bound seed state records model (by omega)).1
    intro point member
    change point ∈ [PaperCertificateSpaceModel.dictionaryWords state] at member
    rw [List.mem_singleton.mp member]
    omega
  | ask action words next ih =>
    have occupied : records.length ≤ keys := bounded.1
    have bits := room_bits seed state records model hw (by omega)
    let out := step state.cursor seed state.table state.count action
    have checked := step_correct seed state records action model bits
    have nextBound : Throughout (fun rs => rs.length ≤ keys)
        (next out.value.2) out.value.1.cursor (after records action) := by
      rw [checked.2.1,checked.2.2.2]
      exact bounded.2
    intro point member
    change point ∈ PaperWholeSpaceDictionary.stepPoints state seed action ++
      PaperWholeSpaceDictionary.programPoints seed (next out.value.2) out.value.1 at member
    rcases List.mem_append.mp member with before | after
    · have localPeak := PaperWholeSpaceDictionaryBounds.step_bound seed state records action model bits point before
      omega
    · exact ih out.value.2 out.value.1 (PaperHashChain.after records action) checked.1 nextBound point after

end DynamicLexBFS.PaperWholeSpaceRequestStates
