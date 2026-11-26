# Fresh LexBFS mathematical replay

The [complete audit root](LexBFSCompleteAudit.lean) checks the exact
[initialized theorem](WHOLE_SPACE_TARGETS.json) and the local correctness,
complexity, certificate, verifier and lower-bound results. The
[round 158 receipt](https://github.com/GregoryMorse/dyngraph/blob/92cd975b527a3b929e08e54ff482ac21979ecdf2/bfs/formal/paper/evidence/wholespace_158/scoped_audit.json) covers the
initialized theorem and 194 other declarations using the source-keyed
compile cache and a fresh imported kernel. The
[round 159 receipt](https://github.com/GregoryMorse/dyngraph/blob/92cd975b527a3b929e08e54ff482ac21979ecdf2/bfs/formal/paper/evidence/static_witnesses_159/receipt.json) covers the
four-point converse and the exact shortcut distance witnesses from fresh
sources and a fresh imported kernel.

The [round 165 receipt](https://github.com/GregoryMorse/dyngraph/blob/92cd975b527a3b929e08e54ff482ac21979ecdf2/bfs/formal/paper/evidence/fresh_replay_165/receipt.json) records
the complete cache-free build of 1,006 source modules and the fresh
imported-kernel acceptance of 215 declarations. The
[printed types and axioms](https://github.com/GregoryMorse/dyngraph/blob/92cd975b527a3b929e08e54ff482ac21979ecdf2/bfs/formal/paper/evidence/fresh_replay_165/LexBFSAudit.log)
and [kernel log](https://github.com/GregoryMorse/dyngraph/blob/92cd975b527a3b929e08e54ff482ac21979ecdf2/bfs/formal/paper/evidence/fresh_replay_165/kernel.log) have separate
hashes in the receipt. The source, types and axioms of the 201 names
in the [round 160 core receipt](https://github.com/GregoryMorse/dyngraph/blob/92cd975b527a3b929e08e54ff482ac21979ecdf2/bfs/formal/paper/evidence/fresh_replay_160/receipt.json)
match exactly. The earlier GitHub workflow used this receipt.

The [round 166 receipt](evidence/fresh_replay_166/receipt.json) adds
`PaperConventionalSlice.recorded_conversion` and its two supporting theorems
for the corrected first-leaf-child sentence in `def:slicetree`. It freshly
builds 1,007 current source modules and checks 218 declarations with the
imported kernel under Lean 4.35.0-rc3. The earlier 165 receipt and its hashes
remain unchanged. The GitHub workflow now expects the 166 receipt.

Build the source-only replay input from the repository root.

```bash
mkdir -p tmp
python3 -B bfs/formal/paper/replay.py prepare \
  bfs/formal/paper bfs/formal/paper/LexBFSCompleteAudit.lean tmp/lexbfs-input.zip
```

The archive contains 1,007 source modules, the generated closure manifest
and the audit root with 218 checks. Source bytes and hashes are preserved,
including existing line endings. The archive excludes manuscripts and
compiled objects.

Run the fresh replay on a Linux runner with cgroup v2, systemd and Elan.

```bash
elan toolchain install leanprover/lean4:v4.35.0-rc3
systemd-run --user --wait --pipe --collect --service-type=exec \
  --unit=codex-bfs-lex-replay-local --working-directory="$PWD" \
  --setenv="PATH=$PATH" \
  --property=MemoryMax=8000000000 --property=MemorySwapMax=0 \
  --property=TasksMax=64 --property=RuntimeMaxSec=4200 \
  /usr/bin/python3 -B bfs/formal/paper/replay.py replay \
  tmp/lexbfs-input.zip tmp/lexbfs-replay \
  --expected bfs/formal/paper/evidence/fresh_replay_166/receipt.json
```

The verifier compiles each source in dependency order, records the printed
types and axiom sets, then runs `leanchecker --fresh --verbose` on the
imported audit root. The result directory retains the source manifest and
logs, and the successful receipt records the exact compiler, source hashes,
declared axiom sets and fresh-kernel result.
