# Dynamic Lexicographic Breadth-First Search via Pivot-Tree Certificates

The corrected manuscript's mathematical verification uses Lean 4.35.0-rc3.
It covers the initialized pseudocode, including correctness, termination,
retained-seed expected suffix work and simultaneous modeled space. The
Python comparisons and benchmarks provide separate empirical evidence.
[Current statement and receipt map](formal/paper/LEXBFS_CLAIMS.md) ·
[Proof packages](PALOMAR_PACKAGING.md)

### Scope of the earlier Lean/Python adapters

Several core results are machine-checked in Lean 4: the replay/four-point
characterization, the boundary correction and history equality up to
leaf-member permutation, completeness and validity of a functional update,
the certificate-size bound, the suffix event charge, a stored-access fringe
procedure with an explicit operation charge, and the $n\ge5$ directed
instability theorem with its in-place write lower bound. The shipped Python
implementation, its state refinement, and the expected suffix-sensitive
update-time theorem are not formally verified.

Supplement for the manuscript of that title. SPEC.md describes current
behavior. HISTORY.md preserves superseded designs and earlier review notes;
its old claims and timing numbers are not the current specification.

## Reproduce

All five tables were regenerated on 2026-10-27 after the ordinary-BFS
new-head correction. The raw records reproduce the summaries, reconstructed
workloads and five table bodies. The timing source hashes identify that
campaign. [Release checks](PALOMAR_PACKAGING.md)

The Python workflows use the standard library. The optional formal component
checks need the separately installed pinned Lean toolchain (see formal/README.md).
CPython 3.12 or later is recommended. The current timings use CPython 3.9.25 on
Linux with an AMD EPYC 7513 CPU; summaries and tables were independently checked
under CPython 3.14.5 on Windows.
Run each command from the extracted artifact root:

    python bfs/test_bfs_tree.py
    python bfs/test_nolex_insertion.py
    python bfs/lex_cert.py
    python bfs/bfs_inc.py
    python bfs/bfs_dec.py

The correctness suites validate every update using replay, the four-point
condition, independent reachability/distances, complete auxiliary-state
checks, and comparison with a fresh certificate on the maintained order.
round11.log records the executed correctness and complexity regressions.

Regenerate all runtime data and the three per-class manuscript tables:

    python bfs/run_bench.py

This uses bench_paper.py's process-isolated protocol and checkpoints each
worker. If interrupted, resume with:

    python bfs/run_bench.py --resume

Resumption verifies executable-source and raw-content hashes. The campaign
overwrites paper_data5.json, bfs/raw/*.json.gz and the three per-class table
bodies. Timing depends on the machine and load; allow substantial time.
round10.log records campaign starts and completions.
Direct execution of bench_paper.py also runs the complete campaign, without
resumption; use run_bench.py to generate the checkpoint required by packaging.

Generate the two additional whole-workload and drift tables from the new raw data:

    python bfs/analyze_workloads.py
    python bfs/analyze_workloads.py --check

These derive timing ratios from the frozen per-operation records, without
retiming, and independently reconstruct reachable sets along each workload.
They write workload_analysis.json and the two new table bodies. After a new
timing campaign, regenerate these before using --check or packaging.

Recompute every summary and all five table bodies from existing raw data:

    python -B -c "import sys,runpy; sys.path.insert(0,'bfs/formal'); from evidence_storage import activate_history; activate_history(); runpy.run_path('bfs/formal/completion_2026-10-11/restore_runtime_raw.py',run_name='__main__')"
    python -c "import sys,json; from pathlib import Path; sys.path.insert(0,'bfs'); import bench_paper; Path('bfs_paper').mkdir(exist_ok=True); bench_paper.emit_tables(json.loads(Path('bfs/paper_data5.json').read_text())['families'],'bfs_paper')"
    python bfs/analyze_workloads.py
    python bfs/verify_paper_data.py

In a repository checkout with the retained evidence objects, the first
command reads the historical restore helper and checks or restores all
443 raw files. It runs locally. Skip this command when using an extracted
supplement that already contains the raw records. The next two commands
regenerate the paper-only tables in the ignored paper folder; no timings are
rerun. TeX table comparison permits
CRLF/LF line-ending differences while checking all remaining content exactly.

This checks the timing-source hashes, per-class and whole-workload summaries,
both sets of table bodies, independently reconstructed reachability and the
adversarial repetitions. It fails if either additional table is stale.

Run the extended exhaustive checks (checkpointed, four worker processes):

    python bfs/run_exhaustive_updates.py --output exhaustive_results
    python bfs/test_boundary_model.py boundary_model.json

The first command resumes compatible checkpoints automatically. It covers all
20,971,520 labelled loopless n=5 single updates and 589,824 n=4 ordered pairs,
validating both intermediate states. The boundary test separately covers all
valid initial orders at n=2..4 and compares surgery before resume to an
independent set-based prefix replay. Completed counts and source hashes are
in bfs/verification/. No isomorphism reduction is used.

## Implementation and measurement scope

bfs_tree.py provides BFSTree, a graph.Tree subclass using the existing
DLinkedList plus direct child handles. Dynamic maintenance and both rebuild
baselines use it. test_bfs_tree.py checks behavior against the original tree
and forbids hidden child-list scans on sparse update families through n=2048.

lex_cert.py contains replay, certificates and shared update machinery;
bfs_inc.py and bfs_dec.py contain updates and tests; bfs_lex.py contains the
four-point check and a separate static search implementation. graph.py is
the shared graph/partition module. Top-level bfs.py is a NON-EXECUTABLE
provenance snapshot of the earlier non-lexicographic layer; its optional
imports are not shipped and no documented workflow imports it.

The benchmark compares dynamic maintenance with an equivalent-state rebuild
and an order/tree/levels-only rebuild. Core timing excludes graph mutation,
validation, and explicit garbage collection. The end-to-end metric adds
explicit collection for both methods; it is not whole-application latency.
Timing workers validate every 100th operation; the adversarial experiment
validates every update outside its timed region. W is a selected-operation
proxy, not total work or an attainable speedup. P and E measure output
changes under the definitions in the paper.

The 443 compressed raw files contain per-operation timings and counters,
dedicated memory records, and all adversarial rounds. paper_data5.json
contains aggregates, the protocol, dates and source hashes.
bench_checkpoint.json records worker content hashes. The regenerated
table bodies remain in the ignored `bfs_paper/` folder and are excluded from
the public supplement. The generators and numerical records are included.

## Integrity and provenance

LICENSE contains the repository's MIT software license. VERSION.txt states
the local commit and whether every packaged file actually matches it.
Ignored/untracked data do not become certified by a clean git status.
SHA256SUMS covers every archive member except SHA256SUMS itself, including
VERSION.txt. Development builds are labelled; public availability and a
release pin must be verified separately before publication.

The original adapter archive uses the allowlist and 4.33.1 receipts in
`make_bfs_artifact.py`. The current Lean statement comparisons and fresh
4.35.0-rc3 proof packages use the separate source-bound exporter.
[Proof packages](PALOMAR_PACKAGING.md)

## Use of AI tools

Anthropic Claude Fable 5 (High) assisted the author with implementation,
tests, benchmark design/execution, artifact preparation and mathematical
development. OpenAI GPT-5.6 (Extra High, chat interface) provided adversarial
internal review. OpenAI Astra (Extra High, Codex interface) audited proofs,
references and artifact, repaired the BFS child representation, added
complexity regressions, regenerated experiments, developed the Lean formalization, and revised the manuscript and supplement. These are AI-assisted
internal checks, not independent human peer review. The historical Lean 4.33.1
development checks complete functional order/history/parent updates and
the general directed instability/in-place write bound. It does not verify
the full paper, Python heap semantics or complete runtime bound
(formal/README.md).
The author takes responsibility
for the content. See the manuscript for the complete disclosure.

## Expanded formal verification

The active pin is leanprover/lean4:v4.35.0-rc3, requested on October 6.
Versioned development evidence and open gates are tracked in
formal/completion_2026-10-11/. A final whole-source audit is still required;
prior 4.33.1 reports and frozen bundles retain their original version.
The floating stable alias is not used.
All verification runs sequentially through the process-tree quota runner,
with limits stricter than the requested 2 GB total ceiling.

    python lnf/formal/tools/memory_exec.py --stats lean_check_memory.json -- python bfs/formal/check.py --output lean_check.json
    python lnf/formal/tools/memory_exec.py --stats lean_reference_memory.json -- python bfs/test_lean_reference.py --output lean_reference.json
    python lnf/formal/tools/memory_exec.py --stats lean_stored_memory.json -- python bfs/test_lean_stored.py --output lean_stored.json

The first command builds all proof sources in a fresh directory, audits all
theorems and replays the compiled proofs and imports through the bundled
Lean kernel checker. The second decodes actual Python histories/maps, compares corrections and
parent values, and independently validates the complete orders now computed
by Lean on all 94,184 updates in the all-valid-order n=2..4 universe.
The same run compares the concrete certificate's parent links and cell
birth times, leaf-input coverage, exact ordered fringe groups and visit
counters with the proved fringe-stage definitions. It also executes the
separate stored-access fringe program, compares its groups and checks its
deterministic charge. Legal recording now supplies mathematical input
coverage and exact ordered reconstruction. The later maintained-store pipeline below proves construction and
maintenance with selected operation counts. Expected representation costs
and the complete expected update-time theorem remain outside Lean.
The sources, theorem signatures, dependency lists and completed evidence are
in formal/ and verification/. No prebuilt oleans are needed or packaged.

The additional scale audit replays 48,040 existing updates without timing
them and records 21,704 production fringe calls through n=2000. All calls
pass visits <= s+2e and the selected-primitive envelope 12s+10e. The raw
counts, definitions and scatter plot are in verification/fringe_scale/.

    python bfs/check_fringe_scale.py --output fringe_scale
    python bfs/plot_fringe_scale.py fringe_scale

The optional plot command requires Matplotlib; the audit uses the standard
library. These finite Python counts differ from the Lean program's charge.
Neither is expected hashing time or a full-update primitive count. Original
runtime records and all five paper table files are unchanged.

CellUpdate composes FringeProgram reconstruction, boundary correction and
cell-list completion with exact equality to the scanning reference. The later
CircularLevelCore/CircularRawUpdate pipeline constructs and maintains the
indexed stores, circular child lists and boundary array. Its same-execution
correctness and suffix-sensitive selected-operation bound are checked in the
1976-declaration primary development. It does not prove expected hash-table
costs, allocation/lifecycle, full dispatch/registration or the Python heap.

The third command freshly builds this maintained-state pipeline and compares
4,237 initial searches and 23,892 updates, including actual adjacency order,
deletion streams and 18,005 exact sibling-order comparisons when selected
orders agree. Different valid tie orders are checked independently. Selected
charges are not measured Python primitives or latency. See formal/README.md
for the finite universe and formal/PRIMITIVE_MODEL.md for the cost units of
these historical adapters. [Current paper proof](formal/paper/LEXBFS_CLAIMS.md)

    python bfs/analyze_fringe_scale.py bfs/verification/fringe_scale

The resulting RATIOS.md/CSV/JSON give the requested per-configuration
Python-count/(16s+8e) distributions. The tracer observes original Python
fringe_at code. Its counts differ from the Lean normalization, so these
ratios are descriptive and do not establish tightness of Lean constants.
Allocations are reported separately and excluded from the numerator. The
same qualification now appears immediately before the ratio table.

The path generator ignores its seed argument. A separate untimed check
therefore uses ten explicit root-preserving relabelings at n=2000, with
40 updates each, plus a 40-update identity reproduction of the old trace:

    python bfs/check_fringe_adversarial.py --output fringe_adversarial

The supplied results are in verification/fringe_adversarial/. All 440
updates passed full state validation and the counter bounds. The 400
additional calls have the same counter profile as the identity input.
These are isomorphic representations of one family, not independent graph
samples or new latency measurements. The original campaign remains separate.
formal/NEXT_PROOF_OBLIGATIONS.md distinguishes local functional composition
from the full suffix-sensitive runtime and mutable representation proofs.

VerifierSuite.results now checks the event-tree verifier and all three
recoveries in the valid-order domain. The selected charge includes graph
measurement and real heap/member extraction. Supplied cached pointer
maps and physical/expected cost are excluded; see formal/PRIMITIVE_MODEL.md.
