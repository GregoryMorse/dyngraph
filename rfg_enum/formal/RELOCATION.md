# Current enumeration formalization

`rfg_enum/formal` is the authoritative Lean project in the `dyngraph`
monorepo. It replaces both the old `enum_paper/formal` working tree and the
separate publication-workspace role. No separate GitHub repository is needed.

The imported proof sources are byte-identical to the verified publication
port at commit `79852d35afab646795dcbe6827ca350956b4588e`. No Lean proof,
counting function, sequence term or offset was changed for this relocation.
Current source bindings are checked against the complete kernel and Comparator
reports in `development/whole-paper-interface`.

Historical OEIS certificate source hashes describe the original reviewed
inputs, not the differently encoded module-system files. `formal_evidence.py`
checks the complete present source closure and exact original-to-port mapping
before resolving those historical inputs. Declaration lookups require an
explicit migrated counterpart; unmatched compiler auxiliaries are not promoted
and no parent theorem or dummy alias substitutes for a missing declaration.
Certificate metadata and the old audit selector text are evidence, not a second
active proof corpus. The old sources can be recovered from Git history at the
original-tree commit recorded in `RELOCATION.json`.

From the repository root:

```sh
python -B -m rfg_enum.build_oeis_proof_ledger
python -B -m rfg_enum.probes.verify_formal_relocation
cd rfg_enum/formal
python -B development/whole-paper-interface/check_candidate.py development/whole-paper-interface
```

The last command deliberately reports the outstanding publication-size gate:
all 74 development rows passed comparison, but their current statement is
oversized. The root comparison pair remains the 43-row control. Relocation
does not close statement compaction, full-scope root migration, monorepo-wide
Palomar checks or exact-public-commit CI. No release or submission is implied.

The private manuscript and all compiled caches are excluded from code bundles.
The historical reconstruction recipe is retained as
`evidence/migration/prepare_port.py.txt`, not as an active builder that expects
the retired source tree.
