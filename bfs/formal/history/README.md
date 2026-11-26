# BFS historical evidence

The normal checkout keeps the accepted ordinary BFS and LexBFS replay sources
and receipts. The dated development runs and original storage indexes moved
to [Git commit 92cd975b52](https://github.com/GregoryMorse/dyngraph/tree/92cd975b527a3b929e08e54ff482ac21979ecdf2/bfs/formal).
`retired_checkout.json.gz` records the original path, blob ID, size and SHA-256
of each moved file. The current GitHub workflows use the proof sources and
frozen receipts directly.

Use `archive_history.py list`, `read` and `restore` for historical files. A
full clone contains the published checkout snapshot. In a shallow clone, fetch
`92cd975b527a3b929e08e54ff482ac21979ecdf2` explicitly. The older local evidence
below has its own recovery commit and tag. When a name was reused, the reader
keeps the older indexed version. Inspect the published commit directly for the
version that was present at publication.

## Original local archive

Historical audit bundles, failed-run archives, repeated reports and one-use
scripts are retained in local Git history rather than copied into the working
folder. This directory contains the exact path/blob/size/SHA-256 index and the
storage verification and cleanup receipts.

Recovery snapshot: `394a0c2fd148937e29ab260f08801cce3b1d2f4f`.
Permanent local tag: `bfs-evidence-before-cleanup-2026-11-07`.
Do not remove that reference or rewrite away its history without first exporting
and verifying the indexed objects. No remote host is needed to recover them.

The original cleanup kept the Lean sources, manuscript assets and active B2 draft. Since
the 2026-11-08 publication cleanup, manuscripts and paper-only tables live in
ignored `bfs_paper/`, including `bfs_paper/private_history/` for legacy copies.
The old inventory and receipts below are frozen descriptions of their original
inputs; they are not fresh publication checks. See
`publication_2026-11-08/` for the new preservation and publication receipts.
The
current accepted public source pin remains 1020 (B1); B2 remains unaccepted and
the proof goal remains paused. No mathematical result or old receipt was
upgraded by this cleanup. Historical path names and receipt hashes are unchanged.

## Reading and recovery

List archived paths:

```powershell
python bfs/formal/archive_history.py list '*R11_public_component_990*'
```

Read a historical text file without recreating the old directory:

```powershell
python bfs/formal/archive_history.py read bfs/formal/completion_2026-10-11/R11_public_component_990/spec.json
```

Restore an exact file to a new location when needed:

```powershell
python bfs/formal/archive_history.py restore bfs/formal/completion_2026-10-11/R11_public_component_990/results.zip --output tmp/bfs-recovery/results-990.zip
```

The restored bytes must match the indexed SHA-256. The local recovery tag also
supports ordinary `git show <tag>:<historical-path>`. Avoid redirecting binary
Git output through Windows PowerShell text redirection; use the restore command.

## Verification compatibility

`bfs/formal/evidence_storage.py` provides an explicit, read-only history view to
the current Python verification process. The guarded BFS runner enables it after
checking the unchanged resource quotas; the read-only ledger validator also
enables it. It resolves only exact, missing BFS paths listed in the index.
Existing physical files take precedence.

This view supports byte/text reads, ZIP reads, historical Python imports,
`runpy`, path existence and directory globs. Git blobs are streamed through a
small temporary spool, and every fetched blob's entire size and SHA-256 are
checked. The original validators continue to read and hash the original bytes;
the adapter never returns an expected hash in place of data and never bypasses
a type, axiom, source-pin or kernel check. Logical historical paths can therefore
still appear in frozen reports even though their working copies are archived.

Only storage-related tooling was adapted. Exact pre-cleanup versions are in the
recovery snapshot. The SSH/SCP entry point closes the idle Git reader before
starting external commands, preserving the existing child-process quota.
Reading this archive starts no Lean solve, SSH connection, watcher or proof job.
Use a full Git clone (or fetch the retained evidence history) when running old
receipt audits; a shallow checkout may lack the indexed blobs. Missing or
corrupt blobs fail closed. The fresh public proof artifact should contain its
own current sources and checks, rather than depend on old development caches.

## Keeping the working folder small

Keep live proof sources, the first source freeze and the current accepted/latest
working runs. Archive retired run evidence after each accepted delivery, using a
new reachable Git checkpoint and a verified inventory. Never accumulate another
full source/object ZIP for every failed attempt in the working folder. Do not
delete old receipts, rewrite their source keys, or treat archived evidence as a
fresh proof check. Do not add background archivers or checkpoint watchers.

`archive_history.py` separates inventory, complete Git-byte verification and
pruning. Pruning is limited to the indexed BFS paths, checks the current bytes
again, verifies resolved targets, and removes only empty directories. It
preserves original arXiv source TARs; those private manuscript archives now
belong in the ignored paper folder. A completed storage verification receipt is
required before any indexed working copy can be removed.

After committing a later delivery, create a new named segment instead of
overwriting the initial inventory:

```powershell
python lnf/formal/tools/memory_exec.py --stats tmp/bfs-history-plan.json -- python bfs/formal/archive_history.py --segment C02B3 plan --commit HEAD
python lnf/formal/tools/memory_exec.py --stats tmp/bfs-history-verify.json -- python bfs/formal/archive_history.py --segment C02B3 verify
python lnf/formal/tools/memory_exec.py --stats tmp/bfs-history-prune.json -- python bfs/formal/archive_history.py --segment C02B3 prune
```

Choose a new segment name each time and commit its index and receipts. The
reader combines immutable segments and rejects attempts to assign different
bytes to an existing historical path. The planner derives the live accepted,
first-source and latest-run directories from the current pin and proof card.
These commands perform storage maintenance only. They start no proof job.

## Publication boundary

The existing Git history intentionally retains the pre-cleanup snapshot,
including older manuscripts and manuscript-bearing review bundles. It was not
rewritten. The frozen recovery index records historical Git objects; it is not
a manuscript-free export of that history. Do not export historical paper blobs
or restore review bundles into a public recovery archive. Keep any required
private restoration under `bfs_paper/`. Public source ZIPs must be checked by
content as well as by their outer filenames.

Run `check_publication.py` through the guarded runner for the current committed
BFS tree, ZIP/TAR members, every physical Lean file, and comparison against the
unchanged frozen proof-source hashes. It does not replay Lean or audit the
contents of every old Git archive. `verify_plan.py` still checks its original
manuscript hashes using the ignored private inputs; it is a local audit and
requires those private files. Its manuscript diff is written there too.
