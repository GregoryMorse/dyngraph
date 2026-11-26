# Paused server WIP — not part of the verified merge

All changed/new Lean sources after auditeda47c89511919 are preserved byte for
byte as `.lean.md`, with original paths and SHA256 in RECOVERED.json. The full
immutable source snapshot is also recovered in the ignored local checkpoint
store. These files are outside the compiled tree.

The final3 modules passed a focused build, but the whole WIP audit failed at an
import collision between SourceUfHelperReferences and SourceUfForeignHelperReferences:
both declare sourceUfInsertionRestore_dfsReferences. Before further continuation,
resolve that naming/import collision without deleting either result, then
register/bind the final3 receiver modules. The saved handoff/generator/logs
retain exact domains. Do not resume the server Goal without explicit instruction.
