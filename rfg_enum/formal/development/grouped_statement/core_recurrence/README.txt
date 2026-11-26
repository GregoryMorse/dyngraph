Derived source dependency manifest and native declaration inventory only.

The size-only literal control was not independently compiled. Its temporary
Lean files, Solution wrapper and comparator configuration are removed by the
generator; their measured source hash remains in INVENTORY.json. They can be
regenerated, and no native proof, public program or passing artifact is removed.
The retained passing independent candidate is ../explicit_core.

PORT_DEPENDENCIES.json is derived, not relabeled raw Lean output. Exactly five
registered implementation bodies are replaced by their native type closures;
full independently checked satisfaction/uniqueness proofs are retained. Only
previously audited source proof prerequisites are added back for elaboration.
