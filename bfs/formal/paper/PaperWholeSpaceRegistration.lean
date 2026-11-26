module
public import PaperWholeSpaceInitialBound

@[expose] public section

/-! D4 / LEX:extra:registration and complexity:certificate_space. The
registration client obtains its request bound and next registers from the
existing proof of the actual batch. The per-bank key bound is only for the
old state. No post-registration occupancy or control-flow premise is used. -/
namespace DynamicLexBFS.PaperWholeSpaceRegistration
open PaperBankProgram PaperAffineHash PaperGraphSupport

theorem bank_space {width : Nat} (bits : Nat) (E : Nat → Nat → Bool)
    (r : Nat) (V order vertices : List Nat) (state : PaperStoredRegistration.State Nat)
    (hm : PaperStoredRegistration.Model E r V order state) (hr : r ∈ V)
    (hn : V.Nodup) (hs : Support E V)
    (records : Records) (cursors : Cursors) (stores : Stores) (seed : Seed width)
    (model : Models seed stores records cursors)
    (represented : PaperMachineWord.Rep bits (records .certificate) state.base.base.base.core.machine.base)
    (closed : PaperMachineWord.Closed bits state.base.base.base.core.machine.base)
    (done : PaperPositionWordModel.Rep bits (records .done) state.base.base.base.core.machine.done)
    (doneClosed : PaperFringeMean.Closed bits state.base.base.base.core.machine.done)
    (memo : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (hw : 2*bits+4 ≤ width) (hsize : 7 < 2^bits)
    (labels : ∀ v, v ∈ vertices → PaperMemberWordModel.Vertex bits v)
    (nodeRoom : state.base.base.base.core.machine.base.certificate.next+2*vertices.length+2 < 2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (state.base.base.base.core.machine.base.nextSlot+vertices.length+1))
    (registeredRoom : state.base.base.base.core.registered+vertices.length+1 < 2^bits)
    (dictionaryRoom : Room width records (128*vertices.length))
    (keys : Nat) (occupancy : ∀ bank, (records bank).length ≤ keys) :
    let program := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload state) vertices
    ∀ point, point ∈ PaperWholeSpaceBank.points seed program stores →
      point ≤ 148 * (keys + 128*vertices.length + 1) := by
  let program := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload state) vertices
  have semantic := PaperRegistrationBatch.correct (width:=width) bits E r V order vertices state hm hr hn hs
    records cursors represented closed done doneClosed memo hw hsize labels nodeRoom slotRoom registeredRoom
  have calls : (meaning program records cursors).calls ≤ 128*vertices.length := semantic.calls
  have room : Room width records (meaning program records cursors).calls := by
    intro bank
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left calls _) (dictionaryRoom bank)
  have checked := PaperWholeSpaceBankBound.bound (by omega : 2 ≤ width) seed program stores records cursors
    model room keys occupancy
  dsimp only
  intro point member
  exact Nat.le_trans (checked point member)
    (Nat.mul_le_mul_left 148 (Nat.add_le_add_right (Nat.add_le_add_left calls _) 1))

end DynamicLexBFS.PaperWholeSpaceRegistration
