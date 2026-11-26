module
public meta import Lean
import all Lean.Meta.Match.Match

/-! Merging independent source modules can rename reused match auxiliaries.
Reset only the compiler's local matcher memo table, never any declaration,
axiom, expression, kernel state, comparison rule or exported proof.
This small control checks the standard API before using it in a statement. -/
@[expose] public section
namespace RegistryMatchCacheControls

def first : Nat → Nat | 0 => 0 | n+1 => n

run_elab Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState env {}

def second : Nat → Nat | 0 => 0 | n+1 => n

theorem reset_preserves_function : first = second := by
  funext n
  cases n <;> rfl

run_elab do
  let first ← Lean.getConstInfo ``first.match_1
  let second ← Lean.getConstInfo ``second.match_1
  unless first.type == second.type do
    throwError "Reset changed the generated matcher's mathematical type"
  Lean.logInfo "Separate match auxiliaries exist with identical mathematical types."

end RegistryMatchCacheControls
