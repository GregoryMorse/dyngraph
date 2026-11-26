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
