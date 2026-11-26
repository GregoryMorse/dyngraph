# Public proof and code snapshot

The public tree contains the implementation, mathematical Lean
formalizations, replay tools and code/data supplements. Manuscript source,
paper-only figures and tables, and private submission packets are maintained
separately. Historical reports describe the source versions and scope they
actually checked; they are not fresh results for this checkout.

| Area | Current verification route |
| --- | --- |
| SCC and reachability | `sccreach/formal` and the SCC Lean proof audit. `source_manifest.py --verify-public` authenticates the frozen implementation; the full manifest check requires the separately maintained paper inputs. |
| Enumeration | `rfg_enum/formal` and the enum Lean proof audit. The three independent Palomar subjects preserve the underlying 74-obligation audit. The large optional refined-assembly cache is available in the full supplement. |
| BFS and LexBFS | The ordinary and LexBFS frozen-input replay workflows and the LexBFS code-supplement replay. Raw historical run dumps are not needed for these replays and remain in the local evidence archive. |
| Loop nesting forests | `lnf/formal` and the LNF Lean proof audit. Public replay checks the source-bound proof and axiom receipts; it does not re-inventory the private manuscripts or certify the Python implementation. |
| Dominators | `dom/`, including the SGL work and its experiments. The general decremental research is distinct and is not a closed theorem. |

Fresh GitHub proof builds, a passing Palomar preflight, and actual registry
acceptance are separate checks. In particular, Palomar's whole-checkout size
limit is not a GitHub Actions limit; the manual registry preflight retains
that gate.

The [code and data archive instructions](artifacts/README.md) restore
optional ZIPs from a public pinned commit, and identify the matching
benchmark corpus. The mandatory proof builds do not download those files.
Historical pre-module BFS sources under `bfs/formal/` and the frozen
`lnf/formal/witnesses/baseline_20261018/LNF.lean` remain in commit
`5007e8d378e1f98b7468afadaea5ed4fd275e000`. Neither active BFS source
manifest references those BFS files, and the old LNF root is not used by
the migrated proof replay. Keep them out of the Palomar checkout.

The manual preflight selects three enumeration interfaces, SCC/reachability,
ordinary BFS, and LexBFS. The two BFS Lake projects contain byte-identical
source closures materialized with `bfs/formal/palomar/package.py`; the
canonical source files and frozen receipts have not been rewritten. Their
separate presence is needed for Palomar to consume the pinned Git snapshot
directly. The native LNF proof ledger is not an independent Palomar
interface for either paper.
