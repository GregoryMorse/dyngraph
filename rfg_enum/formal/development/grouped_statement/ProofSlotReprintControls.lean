module
public meta import ProofSlotReprint

/-! Negative and positive controls for the source-generation diagnostic.
These are not registry claims or a replacement for either kernel checker. -/
@[expose] public section
namespace ProofSlotTests

def pair : {n : Nat // n = 3} := ⟨3, rfl⟩
def predicate : Prop := (0 : Nat) = 1

end ProofSlotTests

public meta section
open Lean Meta Elab Command

elab "#proof_slot_controls" : command => do
  liftTermElabM do
    let .defnInfo pair ← getConstInfo ``ProofSlotTests.pair |
      throwError "Pair control is not a definition"
    let (pairValue, proofCount, _) ← proofSlotValue pair.value
    unless proofCount > 0 && (← isDefEq pairValue pair.value) do
      throwError "Typed proof-field replacement control failed"
    let .defnInfo predicate ← getConstInfo ``ProofSlotTests.predicate |
      throwError "Predicate control is not a definition"
    if ← isProof predicate.value then
      throwError "A proposition-valued predicate was mistaken for a proof"
    let (predicateValue, predicateProofs, _) ← proofSlotValue predicate.value
    unless predicateProofs == 0 && predicateValue == predicate.value do
      throwError "Predicate-body preservation control failed"
    let (zero, zeroProofs, _) ← proofSlotValue (mkNatLit 0)
    unless zeroProofs == 0 && zero == mkNatLit 0 do
      throwError "Ordinary data preservation control failed"
    if ← isDefEq zero (mkNatLit 1) then
      throwError "Different computed values were accepted as equal"
  IO.FS.writeFile "proof_slot_controls.json" (Json.mkObj [
    ("typed_proof_fields_replaced_definitionally", Json.bool true),
    ("proposition_valued_predicates_preserved", Json.bool true),
    ("ordinary_data_preserved", Json.bool true),
    ("changed_computed_value_rejected", Json.bool true),
    ("official_comparator_pass", Json.bool false)]).pretty
  logInfo "Proof-slot positive/negative controls passed."

#proof_slot_controls
