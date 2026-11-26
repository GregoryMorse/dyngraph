# Actual operand-source and register-write setup:727

Twenty new statements in two modules passed under Lean4.35.0-rc3. The exact
existing CPUTarget.compile execution is related to the stored CPU compiler
through a syntax-only Lowered derivation for metadata,field reads/captures,
sequences and branches. Execution equality,source state effects and selected
charge are proved together. Native callbacks have no constructor in this
supporting relation;the full existing runtime compiler still emits its actual
staged callback. No callback-to-skip compiler or replacement executor exists.

Actual generated register addresses discharge load/store separation from the
CPU bank using the existing initial logical Cache and old-register-region
proofs. Every safety condition is instantiated for FieldGenerator.generate,
BackendActions.registerLoad,copy,source(all four Source cases),and writeRegister.
Their emitted full-bank/outside-memory representation is tied to the SAME
existing backend execute functions. Counts are19 for register loads,8 for
copies and23 for register writes;all four operand-source cases have bound40.
Stored StackPrimitive source/write reference results and logical Cache
continuation are derived from those actual executions and the existing same
source reference theorems.

Initial full-bank representation,logical Cache and abstract-state representation
remain explicit. No desired output,cost,visit-count or future readiness field
supplies a conclusion. PairGuard/OperandPair composition and deriving the suffix
Operands predicate at its actual prestate are next;neither is claimed here.
Whole native-callback/controller composition and selected-charge transfer,
finite stored controller/code/continuation/source ownership and construction,
total RAM,same Core/Step/initialized History,graph expected time,ordinary BFS/
both corrected papers and final fresh-source/imported-kernel/CI/public-artifact/
referee/Palomar gates remain.

CURRENT_NATIVE_CHARGE_EXTENSION_727.json and its independent validation pin
the exact retrieved evidence:2 fresh modules/20 statements,71 exact reused
source/object pairs/401 statements,ALL421 literal types/allowed axioms checked.
Failed724-726 sources,scopes,manifests and logs are preserved. Retries change
only proof arithmetic normalization,an unused rewrite,and a deprecated theorem
name;all runtime definitions,theorem headers,targets and quotas are identical.
Strict linting and recursion limits were retained.

The722-727 card adds31 development statements including11 complete-suffix
statements from723,and closes zero full deliverables. Accepted641/3383 and
registered7370/2316 remain unchanged and are not additive with421. No shipped
Python,manuscript,benchmark or table source changed.
