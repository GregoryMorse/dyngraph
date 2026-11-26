module
public import CandidateCertificate

@[expose] public section

/-! S01.model / S02.interfaces, necessary for LEX:prop:verify. These are
costed mathematical record/dictionary clients, not costs of evaluating Lean
functions. A dictionary is represented extensionally by a function; every
executed get/set is charged as a request. Fixed-field records are shared by
reference and all scalar values/labels fit the specified machine word.
`units` uses one unit per dictionary request, solely to state client-volume
bounds. It is NOT a hashing expectation theorem. -/
namespace DynamicLexBFS.PaperVerifierMeter

structure Result (β : Type) where
  value : β
  words : Nat
  requests : Nat

def units {β : Type} (out : Result β) : Nat := out.words+out.requests

end DynamicLexBFS.PaperVerifierMeter
