module
public import PaperWholeSpaceOuterCallers

@[expose] public section

/-! The existing cut drain follows the same reply and budget; each actual
front-cell detachment now also releases the detached slot. -/
namespace DynamicLexBFS.PaperWholeSpaceOuterDrain
open PaperRequestProgram PaperRequestBind

def program (width bits : Nat) : List Nat → Program width Unit
  | [] => .halt () 64
  | _ :: budget =>
    charge 64 (bind (PaperWholeSpaceOuterCallers.pop width bits) (fun found =>
      match found with
      | none => .halt () 0
      | some _ => program width bits budget))

end DynamicLexBFS.PaperWholeSpaceOuterDrain
