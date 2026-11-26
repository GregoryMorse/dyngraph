# Complete CPU bank unlink development result

Checks **808**, **821** and **826** add **35 named statements** to the passing
public-module development: **736 statements / 140 named modules / 895 modules
in the dependency closure**. This is incremental source/type/allowed-axiom
evidence under Lean `leanprover/lean4:v4.35.0-rc3`. Final whole-source and
imported-kernel acceptance, both complete papers and submission gates remain open.

The actual state-only CPU procedure now composes original ingress, argument
loading, setup and hash; the outer clear; root push and unlink preparation;
the inner clear and descent; depth-test/decrement/resume unwind; pop, head and
head write; and bank return. Its complete result refines
`WordHashPhysicalBank.unlink`. Both original clear sites and both resume
branches remain. The result carries full-bank representation, CoreRep, Cache,
actual typed zero depth and the stored-memory reference consequence.

The unwind phase is constructed from actual initialized descent. Its strict
decrease follows from the stored RAM depth and checked decrement/resume effects.
The composition lemma's premises are all instantiated by actual procedures and
source equations; none is left as a desired output, cost or decrease contract.

| Procedure | Selected prepared CPU-operation bound |
| --- | --- |
| Resume | A + 6892 |
| Unwind | (A + 6934) (depth + 1) |
| Initialized inner unlink | (3A + 9682) visits + 7 |
| Full bank unlink | 5A + 7912 + (3A + 9682) visits |

Here A is the existing native-call allowance. The full-bank visit count uses
the original hashed and prefixed source state. These are selected primitive
counts along actual intermediate CPU states. Host evaluation/control, source
construction, allocation and lifetimes are outside these literal counts; the
table does not establish measured latency or a whole-update runtime bound.

Proof repairs preserve runtime definitions, theorem headers and all claimed
bounds. The one reviewed measurement-only refactoring makes the outer profile
return the runtime state directly, retaining its exact cost expression. Outer
erasure is therefore definitional; nontrivial loop erasure remains checked in
`CPUUnwind`. Function-level equalities and explicit state transport avoid
expanding recursive executions while checking wrapper identities. No proof,
memory or timeout limit was raised.

Python, manuscripts and measured runtime tables were unchanged. Their separate
correctness/refinement and publication obligations remain. Next work composes
these bank operations through original erase and owned/control paths, then the
same Core/Step/initialized History. Initial bank/input construction, finite
stored controller/code/source ownership, simultaneous allocated RAM, graph
expectation, ordinary BFS and both manuscripts remain open.
The original graph/query, adaptive-input, raw-world and prefix-conditioning
exclusions remain unchanged.

Exact sources and compiler/type/axiom logs are archived in the three check
folders. [The machine-readable ledger](R11_bank_unlink_progress_826.json)
records archive hashes, twelve runtime-definition hashes, bounds and exclusions.
Failed intermediate attempts remain preserved in their original audit folders.
No final-audit credit or whole-paper completion is claimed.
