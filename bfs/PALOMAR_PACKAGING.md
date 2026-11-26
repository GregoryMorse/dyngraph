# BFS proof artifacts for Palomar

The two corrected manuscripts need their own statement comparisons. The
ordinary BFS source is [arXiv:2604.12370](https://arxiv.org/abs/2604.12370).
The [ordinary BFS claim ledger](formal/ordinary/PAPER_CLAIMS.md) treats
the corrected accounting theorem as the intended statement and records
the original claims it supersedes.

## Release decision snapshot (2026-11-25)

The proof sources are locally staged in two clean, source-only Git
repositories. Ordinary BFS is at `441c3f6e936be57b68e4d7a325c392e7391c730a`
and LexBFS at `a3f7b97a58284bf1d5a569bb6043689338365b5d`.
The [staging receipt](formal/palomar/candidate-staging-213.json) checks every
archived source member against those committed trees. Neither staging
repository has a remote. The current code supplement is the tracked
[`dynlexbfs_code_candidate.zip`](../artifacts/dynlexbfs_code_candidate.zip),
SHA-256 `3ffa1ee28f1de9a6a5d659866458912cfdad509aa357cb0d6b917469d5bf9758`.
The public `GregoryMorse/dyngraph` main branch did not contain the current
`bfs/SPEC.md`, completion ledger or code candidate when checked through the
GitHub connector on 2026-11-25; no public pin is inferred from the local
commits.

Both exact proof commits can be restored even if the temporary staging
directories are removed. The two local proof-only Git bundles are about
3.06 MB total. Use `git clone --branch main <bundle> <directory>` to restore
one. The [recovery receipt](formal/palomar/proof-git-recovery-216.json) lists
their paths and hashes and records a strict Git check on each clean clone,
the absence of manuscript files in all eight bundled commit snapshots,
and the match of every restored Lean source with its pinned proof archive.
The code supplement is a separate release asset.

On 2026-11-26, a fresh full standalone Comparator rebuilt archives made
from those **exact staged Git trees** under the pinned Lean 4.35.0-rc3
toolchain and an 8 GB, zero-swap guard. Ordinary BFS passed the bundled
NanoDa and Lean kernels. LexBFS built successfully and passed Lean's kernel,
then the bundled NanoDa aborted with a worker stack overflow (exit 134).
The [source-bound receipt](formal/palomar/standalone-candidates-217.json)
includes both commit/tree hashes, raw checker verdicts, tool hashes,
resource readings and the hashes of the retained logs. The protected
Palomar workflow and hosted CI still require public commits.

The [pinned static intake receipt](formal/palomar/staged-intake-213.json)
was produced by [a reproducible local helper](formal/palomar/check_staged_intake.py)
calling the exact read-only source, metadata, provenance, comparator, Git
shape, size and toolchain functions at PalomarSubmission commit
`14aa8d6b3c2f14a8540605e37144560b9a00e7e7`. Both staged trees had
zero Lean source-format issues; their metadata and comparator configurations
parsed, and the 384-line/18,447-byte ordinary and 242-line/10,109-byte LexBFS
Challenges met the hard caps. The [guarded run](formal/palomar/staged-intake-213-memory.json)
held a 1.25 GB commit limit and peaked at 91,238,400 committed bytes. This subset discovers the
licence file but does not run SPDX detection or ORCID lookup. The official
`prepare` clones a public repository commit, so a protected preflight and
full checker run remain pending until publication.
The [staged metadata inspection](formal/palomar/staged-metadata-license-218.json)
finds no supplied ORCID fields, which Palomar permits, and both committed
MIT licence files match the pinned SPDX MIT template after whitespace
normalization. Palomar's pinned Licensee detector and the author's licence
choice still need their own checks.

The current private arXiv upload candidates are the ordinary
`dynamicbfs-arxiv-v2-source-citation-2026-11-25.zip` (SHA-256
`8594e7d0ccaa455f17b295707f34472d24a9a440ff653d6d3f8482437fdfa9fa`)
and LexBFS `dynlexbfs-arxiv-source-empirical-2026-11-25.zip` (SHA-256
`20ecfa0f7c7754628994f92a241a2fda6563943f1e6f58c11cb76277135f34b8`).
They are review candidates, not published versions. The hidden arXiv metadata
blocks still require the author's final authorship/affiliation and consent,
rights/licence, report/journal/DOI, submitter and AI-disclosure decisions.
The corrected ordinary public arXiv version, public proof and code pins,
hosted CI, independent human review and Palomar's protected LexBFS checker
disposition remain open. The earlier no-push/no-CI-dispatch instruction
continues to govern these local candidates.

At the preceding NanoDa check, the selected LexBFS theorem and its public
statement were unchanged. Two further proof-structure trials passed the full Lean
kernel but did not clear the pinned NanoDa stack overflow; the exact
[source-bound receipt](formal/palomar/lexbfs/nanoda-induction-study-187-188.json)
locates the first failing private induction declaration. Relevant upstream
NanoDa fixes and the accepted larger-stack independent run are recorded in
the [Palomar checker handoff](formal/palomar/lexbfs/REGISTRY_CHECKER_HANDOFF_DRAFT.md).
The protected checker result and public artifact pins remain open.

The current private arXiv source ZIP contains byte-identical copies of all
five reproduced benchmark tables. The [2026-11-25 bundle check](verification/paper_source_bundle_check_20261125.json)
replayed all 443 raw records against the unchanged timing source hashes.
It also found that the older ignored local `artifacts/dynlexbfs_artifact.zip`
is stale and includes five paper-only table members. That archive is not a
public release candidate and must not be uploaded as the code supplement.
The current Python supplement has a separate [builder](make_current_supplement.py)
and [extracted replay](replay_public_supplement.py); its Lean proof sources
remain in the separate Palomar packages described below.
The [local code supplement receipt](verification/current_code_supplement_214.json)
binds the committed-source ZIP to its extracted checks. These cover the
17 current exhaustive checkpoints, a fresh 94,184-update boundary run,
22,043 fringe calls, and all 443 timing records and five table hashes.
The [code-supplement workflow](../.github/workflows/bfs-code-supplement.yml)
checks that exact ZIP against its receipt, screens its members for paper
files, compares packaged source bytes with the checkout and replays the
benchmark records. The workflow is prepared locally; it has not been run
on GitHub.

A later exact-export bisect found the pinned rc3 NanoDa source's compact
stack-failure boundary at upstream PR #58. Applying that change plus the
narrow `Nat.succ` guard proposed in issue #61 to the rc3 source let an
independently built checker accept the unchanged full LexBFS export at its
default worker stack: 15,617 declarations, zero typechecker errors. The
[two-change patch](formal/palomar/lexbfs/nanoda-rc3-guard-199.patch) and
[hash/resource receipt](formal/palomar/lexbfs/nanoda-rc3-guard-bisect-199.json)
are the current maintainer diagnostic. This does not modify Palomar's
protected bundled checker or constitute a registry pass.
The same exact patch also passed 38 Rust tests and accepted a valid fixture
while rejecting the upstream invalid projection fixture; the
[test and control receipt](formal/palomar/lexbfs/nanoda-rc3-guard-validation-200.json)
records the separate pretty-printer notice and resource guard.

The exact frozen LexBFS `run_bound` theorem now has a 7.66 MB standalone
export. Lean's standalone kernel accepts it, while the bundled NanoDa
overflows with zero OOM events. The [compact reproducer receipt](formal/palomar/lexbfs/nanoda-minimal-repro-190.json)
gives the export roots, hashes, checker configurations and retained local
compressed export location for Palomar maintainer review.
The installed final Lean 4.35.0 NanoDa also overflowed on the identical
export; its [checker-only receipt](formal/palomar/lexbfs/nanoda-final-lean-191.json)
does not justify changing the pinned rc3 proof toolchain.
Current upstream NanoDa master and master with the open `infer_let` PR #71
both accept that compact export at the default stack, but both overflow on
the exact 229 MB full Comparator export with identical two-worker settings.
The [bounded PR comparison](formal/palomar/lexbfs/nanoda-pr71-comparison-194.json)
rules out that PR alone as a remedy for the protected full-export gate.

The [round 189 local source-candidate receipt](formal/palomar/local-source-candidates-189.json)
pins both newly regenerated proof-only ZIPs to commit
`a52695d4a3986d164a16b3ed59e494d619c8e162`. An independent archive
read checked every member against its manifest, all Lean module headers and
line caps, the Challenge caps and the absence of manuscript assets. These
are reviewable local candidates; they do not supply the pending Palomar
metadata or protected LexBFS checker verdict.

The earlier [citation manuscript-alignment receipt](verification/current_manuscript_alignment_citation_20261125.json)
compares the exact current source ZIPs with the preceding proof-aligned
candidates. The ordinary change adds a related-work paragraph and clarifies
the Chechik and Franciosa citations; the LexBFS change retains the linear-time
slice conversion while removing the word "trivial." All theorem and algorithm
environments are byte-identical. The [ordinary citation review](formal/palomar/ordinary-arxiv-citation-review-205.json)
pins a fresh 13-page PDF build and ten cited works. The earlier arXiv auditor
receipt remains historical for its older source ZIP.
The fresh [round 201 referee handoff receipt](formal/palomar/referee-handoff-201.json)
binds the current ordinary and LexBFS ZIPs, their clean-build PDFs, claim
maps, proof receipts and checker diagnostics. All 25 local links in the
updated private brief resolve. The frozen [round 192 receipt](formal/palomar/referee-handoff-192.json)
still identifies its earlier inputs; an independent human report has not
been received.

The earlier [citation claim-environment crosswalk](verification/current_claim_environments_citation_20261125.json)
checks the exact current source ZIPs against all 34 labeled or identified
claim environments and five algorithm environments. Twenty-nine claim
bodies match the historical ledger text exactly. Five current blocks differ:
ordinary complete-work accounting, LexBFS verifier expectation,
the conventions remark, the auxiliary tree/level-pass wording, and the
slice-tree linear-conversion wording. The existing Lean claim maps identify
the corresponding cost, correctness and projection results; the private
reviewer brief now calls these five out explicitly for semantic review.
The fresh [round 202 referee handoff](formal/palomar/referee-handoff-202.json)
binds that updated brief and crosswalk without changing the frozen round
201 receipt. This structural source check is not a new kernel replay or
an independent human verdict.

The [round 206 handoff](formal/palomar/referee-handoff-206.json) binds
the citation-reviewed ordinary source ZIP and PDF, fresh alignment and
crosswalk receipts, and the independent formatted NanoDa guard trial. The
upstream PR review includes merged NanoDa
[#78](https://github.com/ammkrn/nanoda_lib/pull/78), which makes a worker
stack configurable, and open Palomar
[#196](https://github.com/PalomarRegistry/PalomarSubmission/pull/196) and
[#200](https://github.com/PalomarRegistry/PalomarSubmission/pull/200). None
is a protected acceptance of our LexBFS export.

The [slice-definition alignment](verification/current_manuscript_alignment_slice_20261125.json)
records the preceding change to the cited first-leaf-child presentation.
The [current claim crosswalk](verification/current_claim_environments_empirical_20261125.json)
maps the five changed claim blocks. `PaperConventionalSlice.recorded_conversion`
now proves the first-leaf shape, preserved label order and linear conversion
charge on the actual projected tree. The [fresh round 166 replay](formal/paper/evidence/fresh_replay_166/receipt.json)
rebuilt 1,007 source modules and checked 218 declarations with a fresh
imported kernel. The [current empirical alignment](verification/current_manuscript_alignment_empirical_20261125.json)
binds the revised fringe statistics to the shipped per-call records and
checks that all mathematical environments and table members match the
preceding ZIP. The current [ordinary build](formal/palomar/arxiv-build-212.json)
and [LexBFS build](formal/palomar/arxiv-lexbfs-empirical-214.json) both used
TeX Live 2025. For each paper, the build using the shipped
bibliography and the build regenerating it produced byte-identical PDFs.
The PDFs have 13 and 31 pages. arXiv's hosted PDF review remains open.

The [round 207 static preflight](formal/palomar/arxiv-current-static-207.json)
reran the exact auditor script recorded in round 180 on the preceding private
arXiv ZIPs. The [current LexBFS report](../bfs_paper/palomar_review_metadata/submission_audit_2026-11-25/lexbfs-empirical-static.json)
finds the same 9 raw blockers in the revised ZIP; the ordinary ZIP had 8.
Inspection
resolves 3 and 5, respectively, as `00README.json` and TeX-notation false
positives. Five ordinary and four LexBFS static blockers remain: the public
artifact links/pins, and the ordinary paper's exact AI model attribution.
The script's bibliography note is covered by the separately hash-bound clean
builds. The newer Downloads auditor packages were unavailable, and this
round does not claim their version or a fresh hosted arXiv build.

The private Palomar staging repositories contain the round 210 proof snapshots.
The ordinary refresh updates the README and source manifest. The LexBFS
refresh also adds the verified slice conversion, its replay receipt, and
the corresponding project and metadata updates. Every existing Lean module
and the selected Comparator inputs match the preceding commits byte for
byte. The [round 193 receipt](formal/palomar/candidate-staging-193.json)
records those preceding snapshots.

## Repository layout

Prepare a separate small source-only repository for each proof closure. Keep the
verified Lean source bytes, exact dependency manifests, claim ledgers,
replay configuration and MIT licence. The main repository contains about
852 MiB in BFS alone. Palomar limits the submitted checkout to 500 MiB,
so selecting a project subdirectory in the current repository cannot
satisfy that limit. The immutable proof receipts belong with the reviewer
material. [Palomar submission standard](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

Pin both projects to `leanprover/lean4:v4.35.0-rc3`. This meets the current
Palomar minimum of `v4.35.0-rc2` as checked on 2026-11-24.
[Palomar toolchain minimum](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json)

## Statement comparison

Derive one readable `Challenge.lean` per paper from the corresponding claim
ledger. Include the exact graph, update, model and complexity hypotheses.
Resolve its imports using Lean core or a Palomar-approved dependency.
Define any project-specific mathematical statement interfaces in the
Challenge itself. It must fit in 1,000 physical lines and 100 KiB. Keep each
`Solution.lean` declaration's name and type identical to its corresponding
Challenge declaration. The Solution can use the pinned development. Run
Comparator with the three standard axioms and inspect the compared types
against the paper. [Challenge and Comparator requirements](https://palomar-registry.org/how-to-submit)

For ordinary BFS, start the solution bridge at
`OrdinaryBFSPaperCuts.initialized_paper_cuts` and the query, storage and
locality clauses it carries. Include the remaining mathematical claims from
the ordinary ledger that have distinct roots. For LexBFS, start at the
frozen initialized theorem once its complete certificate-space root passes.
Carry the expected cost and simultaneous space for the same execution and
respect the existing independent structural and lower-bound claims in the
LexBFS ledger. Any independent statement interface needs an exact bridge to
the proved definitions and a named comparison root.

## Exit evidence

| Gate | Acceptance evidence |
| --- | --- |
| Ordinary source handoff | Extracted source-only reviewer bundle replays the frozen input and audit-root hashes for 503 modules and 1,243 declarations. The final ordinary receipt is [here](formal/ordinary/evidence/r05-paper-cuts/receipt.json). |
| LexBFS source handoff | The exact initialized type matches the [frozen target](formal/paper/WHOLE_SPACE_TARGETS.json). The [complete fresh-source receipt](formal/paper/evidence/fresh_replay_166/receipt.json) covers 1,007 source modules and 218 declarations. |
| Exact compared claims | Both reviewed Challenge files have exact type-comparison and Lean-kernel evidence. The ordinary standalone Comparator also passes bundled NanoDa; the LexBFS standalone Comparator exits nonzero because bundled NanoDa overflows. |
| Reproducible submission snapshot | Fresh guarded builds run from the exact source commit. The selected project layouts, licence, metadata, import closure and physical source limits pass intake checks. |
| Reference and artifact pins | Each `formalization.yaml` names the corrected paper's precise public version and records the formalization and review history. A public submission uses the full commit hash and the corresponding Comparator path. |

Both selected Challenge interfaces and their standalone source archives
have clean-build and statement-comparison evidence below. The protected
LexBFS NanoDa check and final public submission pins remain open.

## Round 168 baseline comparison snapshots

Run the [exporter](formal/palomar/package.py) from the repository root.
The revision is the common source commit for the independently checked
ordinary and LexBFS interfaces.

```sh
python bfs/formal/palomar/package.py tmp/palomar-review --revision 218b3dae14a719ddea378b64fafb506f2afd25a1
```

The exporter verifies the four accepted receipt hashes and every proof input
before writing ZIPs. Each ZIP includes a member-level SHA-256 manifest, its
receipt pair, the MIT licence, the pinned toolchain and a dependency-free
Lake project. A second export using Python 3.14.5 reproduced both archives
byte for byte.

| Paper | Baseline files | Baseline ZIP SHA-256 |
| --- | ---: | --- |
| Ordinary BFS | 516 | `ec0243d82d9e1db252540644466e884abe1fc5f26051337b5119d7fae7a4ce0f` |
| LexBFS | 1,020 | `d4cf5874e4a16a7ba2cdafc02d13161d7c4e2149e26507664471ce623a2bfb70` |

These baseline archives precede the corrected standalone snapshots from
source commit `906f1f29f1b5f66a8d75532bffa0fe3306df997b`, whose exact
hashes and layout are recorded in the round 170 receipt below.

For the guarded Linux run with the pinned toolchain, set
`COMPARATOR_BWRAP` to an absolute path to an executable copy of the
[thread-limit wrapper](formal/palomar/bwrap_with_thread_limit.py) outside
the unpacked project. Lean 4.35.0-rc3 clears `LEAN_NUM_THREADS` on entry to
its Comparator sandbox. The wrapper sets it to one inside the same
bubblewrap invocation so only one Lean module builds at a time. LexBFS
uses the 7,168 MiB per-process Lean limit from the accepted fresh replay.
The sandbox run also retains its 8 GB process-tree cap and zero swap.
[Upstream thread-limit fix](https://github.com/leanprover/lean4/pull/16514)

The comparison archives are ready for local review. Final
`formalization.yaml` metadata and the public repository commit depend on
the corrected public manuscript and artifact versions.

The [ordinary BFS guide](formal/palomar/ordinary/README.md) and the
[LexBFS guide](formal/palomar/lexbfs/README.md) explain each selected
declaration for reviewers. Exports include the guide from their source
revision when it is present. The original round 168 revision retains its
original README and archive hashes.

## Ordinary BFS statement bridge

The core-only [Challenge](formal/palomar/ordinary/Challenge.lean) states
the initialized mixed-history and per-edit work bounds. Each cut of
the history exposes the reachable order, shortest depths, parent arcs
and the exact query results and charges. The seven update counters use
the same multiplicity as the metered algorithm. The
[Solution](formal/palomar/ordinary/Solution.lean) ties each cut and
charge to the actual indexed initialization and stored transition,
including the actual read and write records. The declared work counts
are projected out of the metered return.

Round 166 adds the published and intermediate adjacency-write record
counts, the FIFO row-space trace, the first insertion boundary with both
arrays live, the deletion detachment and candidate index, the one-arc
numbering family and the shared-chain source-SCC witness. The space
observations use the actual snapshots and metered phase returns. The
numbering bridge retains every permissible order of the changed child
block, the one changed parent and the unchanged shortest distances.

Lean 4.35.0-rc3 compiled both modules independently and checked matching
types and permitted axioms for 11 theorems and 18 realized definitions.
The [round 166 receipt](formal/palomar/ordinary/type-comparison-166.json)
pins the exact input bytes from commit `f7ec3dafaefb` and the underlying
ordinary BFS receipt. The [earlier comparison](formal/palomar/ordinary/type-comparison.json)
records the two-theorem interface at commit `a1320fb42f03`.

Round 169 gives the shared query and FIFO expressions stable transparent
definitions. It expresses the FIFO row scan as a left fold and proves its
equality to the verified queue scan. The one-arc numbering interface uses
explicit finite-index proofs. The [round 169 receipt](formal/palomar/ordinary/type-comparison-169.json)
records the matching independently compiled types and bundled Comparator's
acceptance by both Lean and NanoDa on the source-bound exports. The clean
standalone build checks the same interface from its complete source package.

## LexBFS mathematical statement bridge

The core-only [Challenge](formal/palomar/lexbfs/Challenge.lean) defines
replay on ordered cells, with reachability and four points on the input
graph. The [Solution](formal/palomar/lexbfs/Solution.lean) proves that each
ordered-cell transition is the fringe of its recorded-tree transition.
It transports the four-point equivalence, the universal path/shortcut
Hamming bound and the two direct-write bounds. The
[static receipt](formal/palomar/lexbfs/static-type-kernel-comparison.json)
records the three-theorem interface at commit `c53b294b6d1`.

The initialized theorem exposes the registered universe and edited graph,
rooted replay, exact suffix degree work, per-call and total expected time,
and simultaneous occupied space. The public expectation sums over the
same uniform retained seed for every call. The space observations and
time counters follow the release-aware execution from the same owned
table inputs to the returned state. The representation preconditions
cover the supplied graph indexes, rows and finite word domain. The
[round 167 receipt](formal/palomar/lexbfs/type-comparison-167.json)
records matching separately compiled types and allowed axioms for all
four theorems and three realized definitions.

## Verification and release rounds

| Round | Deliverable | Exit check |
| --- | --- | --- |
| 165 | Accepted complete LexBFS replay and CI pin | Cache-free Lean 4.35.0-rc3 rebuild of 1,006 modules, 215 named declarations, allowed axioms and a fresh imported kernel. CI pins the complete receipt. |
| 166 | Ordinary BFS history, space and lower-bound bridge | Accepted independent compilation and exact type and allowed-axiom comparison from the pinned BFS development. The ordinary round records the covered initialization and update observations above. |
| 167 | LexBFS initialized-history bridge | Accepted independent compilation and exact type and allowed-axiom comparison for initialized correctness, retained-seed time, simultaneous space, replay and instability. |
| 168 | Produce both comparison snapshots | Rebuilt both initial source archives byte for byte and isolated the Comparator build limits and ordinary interface mismatches. |
| 169 | Accept the ordinary BFS interface with two kernels | Bundled Comparator accepts the revised sources via exports generated against the accepted ordinary development. LexBFS uses the verified standalone compiler limit under the serial sandbox build. |
| 170 | Check both standalone source builds | Both archives passed the clean build, statement comparison and Lean kernel. Ordinary BFS also passed NanoDa. The LexBFS transcript records a NanoDa stack overflow. |
| 171 | Resolve the LexBFS independent kernel replay | The exact export passes the official Lean 4.37.0-rc1 NanoDa 0.4.31 with its documented 512 MiB worker stack. Its default 32 MiB worker stack overflows. The pinned rc3 bundled NanoDa also overflows. The independent typecheck is accepted under the larger stack, and Palomar's protected checker configuration still requires a passing run or a registry disposition. |
| 172 | Finalize the public submission pins | Verify metadata, licence, source limits, corrected manuscript references and exact public artifact commits. Record the human referee review separately. |
| 173 | Test the pinned checker with a larger Rust worker-stack environment | A guarded replay of the unchanged export and bundled NanoDa set `RUST_MIN_STACK=536870912` inside the sandbox. It still overflowed without OOM. This launch setting does not clear the protected-checker gate. |
| 174 | Test a bounded proof-term split | An isolated source variant moved the final `run_bound` arithmetic into two private helpers. Lean 4.35.0-rc3 built it and accepted the full export, but bundled NanoDa still overflowed. The frozen proof source was retained. |
| 175 | Prepare local source-only submission candidates | Extracted both frozen proof archives, verified every source-manifest hash, added the matching v0.4 metadata drafts and manual-only pinned Palomar workflow, checked module and Challenge limits, and committed two clean local Git snapshots with no remotes. Corrected public source pins and the Palomar verdict remain open. |
| 176 | Package both corrected paper sources | Built minimal private arXiv ZIPs, checked their members against the fresh manuscript-build hashes, and inspected the reviewed PDFs. No upload occurred. |
| 177 | Rebuild the arXiv ZIPs and test one pinned-checker proof wrapper | Both ZIPs compiled cleanly and rendered identically to their reviewed PDFs. The public `run_bound` statement stayed byte-identical in an isolated trial; Lean accepted its full export but bundled NanoDa still overflowed. The frozen proof source was retained. |
| 178 | Refresh the human-referee handoff | The private brief links both corrected PDFs, exact claim maps, source ZIPs, kernel receipts and the current checker caveat. All 14 local links resolve; both local proof candidates are clean at the recorded commits and have no remotes. No independent report has been received. |
| 179 | Bound the Lean 4.37 migration diagnostic | The unchanged LexBFS candidate failed compilation in two modules. Four isolated proof-only compatibility edits advanced the build, which then failed in a fifth module before Lean or NanoDa checked an export. The newer toolchain bundles the same NanoDa binary whose default stack previously overflowed on the frozen export. Keep the proven 4.35.0-rc3 pin; no trial changes were promoted. |
| 180 | Audit both private arXiv source ZIPs | The recovered auditor extracted each exact ZIP and completed three LaTeX-only shipping runs without BibTeX/Biber. All 14 ordinary and 31 LexBFS pages matched the earlier clean full-source builds in text and 72-dpi pixels. Live arXiv documentation resolved `00README.json` and TeX math false positives. The private audit records remaining metadata, citation, author and public-artifact gates; neither ZIP is labeled submission-ready. |

The [round 170 layout receipt](formal/palomar/standalone-layout-170.json)
checks the exact ZIP hashes from source commit `906f1f29f1b5`. The
ordinary and LexBFS snapshots unpack to 3,790,601 and 7,031,008 bytes.
Their core-only Challenges have 384 and 242 physical lines. Both archives
use the pinned toolchain, a single MIT licence and a self-contained Lake
configuration. The receipt checks every member against its source manifest.

The exact ordinary BFS archive rebuilt all 501 Comparator targets from
clean sources. Comparator accepted 11 theorems and 18 realized definitions,
and Lean and NanoDa both accepted the exported proof.
[Source-bound verdict](formal/palomar/ordinary/standalone-comparator-170.json) ·
[Build and kernel log](formal/palomar/ordinary/standalone-comparator-170.log)

The exact LexBFS archive rebuilt 933 Comparator targets. The statement and
axiom comparison reached the kernel phase, and Lean accepted the exported
proof. NanoDa 0.4.17 stopped with a worker-thread stack overflow. The
combined receipt shows zero cgroup OOM kills and task-limit hits. The
independent replay remains a release gate.
[Source-bound LexBFS verdict](formal/palomar/lexbfs/standalone-comparator-170.json) ·
[Build and kernel log](formal/palomar/lexbfs/standalone-comparator-170.log) ·
[Combined guarded receipt](formal/palomar/standalone-run-170.json)

The independent serial replay used the same 229,102,319-byte export
(`13b9dafec49a2754320c4d0bc241d442dab516afc8060b22cc68fcbfd3f2d019`),
the bundled NanoDa binary, one thread and a 256 MiB process stack. It again
exited 134 with `stack overflow`, after 64.65 seconds. Its guarded cgroup
peaked at 3,223,191,552 bytes, with no OOM kill. This is a checker crash,
not a proof rejection by Lean's kernel. No alternate NanoDa or Lean version
has been accepted as a substitute for the registry's pinned check.
[Serial replay receipt](formal/palomar/lexbfs/nanoda-serial-171.json) ·
[Checker transcript](formal/palomar/lexbfs/nanoda-serial-171.log) ·
[Checker configuration](formal/palomar/lexbfs/nanoda-serial-171-config.json)

A declaration-boundary diagnostic on the exact export found the first
overflow at `DynamicLexBFS.PaperFirstHitPass.run_bound` (export declaration
11,139). The prefix ending at the immediately preceding private proof
declaration (11,138) exited 0 with no typechecker errors; NanoDa could not
pretty-print the axioms for these incomplete prefixes. This identifies the
first failing declaration, not a passing check of the complete export.
The largest memory peak was 3,158,282,240 bytes, again without OOM.
[Localization receipt](formal/palomar/lexbfs/nanoda-localization-171.json) ·
[Diagnostic progress log](formal/palomar/lexbfs/nanoda-localization-171.log)

A focused refactor split the `run_bound` induction from its arithmetic
step without changing the theorem statement. The isolated module compiled
under the pinned Lean. A complete 933-target Comparator rebuild accepted
the changed export in Lean but the bundled NanoDa still overflowed. The
experimental source was preserved locally for diagnosis and was not adopted
into the verified source closure; the committed proof is unchanged.
The installed Lean 4.36.0 NanoDa has the same SHA-256 digest
(`8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8`)
as the pinned rc3 binary. A Lean version change is therefore not supported
as a fix by this test. Upstream documents related NanoDa reduction and
stack failures on Lean 4.35 exports in
[nanoda_lib issue 44](https://github.com/ammkrn/nanoda_lib/issues/44);
that report does not establish the exact cause of this export's crash.

The bundled `con-ron` was also run in its default `--verified` mode with
embedded pins and one worker on the identical export. It installed 14,703
fold records and checked beyond 10,000 of 14,269 pending declarations, then
exited 3 with `fuel exhausted: whnfCore` at
`DynamicLexBFS.PaperRawEntryMean.correct_mean`. Peak guarded memory was
1,459,441,664 bytes without OOM. This is a separate checker limit; it is
neither an independent-kernel acceptance nor a Lean-kernel rejection.
[Con-ron receipt](formal/palomar/lexbfs/conron-verified-171.json) ·
[Checker transcript](formal/palomar/lexbfs/conron-verified-171.log)

The official Lean 4.37.0-rc1 release bundles NanoDa 0.4.31 at source
commit `8de7e0c4ed3052745a7f8725164efd9e76d84c56`. A checker
extracted from that release, after verifying the release asset's SHA-256,
still overflowed with its default 32 MiB worker stack. With the checker
source and the complete rc3 export unchanged, setting its documented
`stack_size_bytes` to 536,870,912 and using one worker returned exit 0.
It checked 15,617 declarations with no typechecker errors. The checker
reported an axiom pretty-printing error after typechecking. Its configuration
treated unpermitted axioms as hard errors. The guarded memory peak was
3,661,180,928 bytes, with no OOM event. This supplies independent checker
acceptance for the frozen proof under the recorded configuration. The
Palomar protected configuration selects the submitted toolchain's bundled
NanoDa and has not accepted this source archive.
[Palomar's security policy](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/SECURITY.md)
classifies an independent-kernel failure alongside Lean acceptance as a
kernel disagreement for the registry to examine. The local replay is
diagnostic evidence, not a registry verdict.
[Accepted checker receipt](formal/palomar/lexbfs/nanoda-released-stack-172.json) ·
[Configuration](formal/palomar/lexbfs/nanoda-released-stack-172-config.json) ·
[Transcript](formal/palomar/lexbfs/nanoda-released-stack-172.log) ·
[Default-stack receipt](formal/palomar/lexbfs/nanoda-released-default-172.json) ·
[Default-stack transcript](formal/palomar/lexbfs/nanoda-released-default-172.log)

The pinned Lean 4.35.0-rc3 NanoDa was also rerun with one worker,
`RUST_MIN_STACK=536870912` in the checker environment, and the same
256 MiB process-stack limit as the earlier serial replay. The frozen
229,102,319-byte export, checker binary and config hashes matched the
earlier attempt. It exited 134 with a worker stack overflow in 41.017
seconds; guarded peak memory was 3,224,391,680 bytes, with no OOM event.
This result does not establish why the setting failed, but it does rule
out treating that environment variable as an observed fix for this
binary. The source tree and Lean 4.35.0-rc3 pin remain unchanged.
[Pinned checker receipt](formal/palomar/lexbfs/nanoda-envstack-173.json) ·
[Configuration](formal/palomar/lexbfs/nanoda-envstack-173-config.json) ·
[Transcript](formal/palomar/lexbfs/nanoda-envstack-173.log)

In the round 174 isolated source experiment, the public statement of
`DynamicLexBFS.PaperFirstHitPass.run_bound` remained identical. A helper
proved its scalar arithmetic and another expressed the metered recursive
step. The changed file had SHA-256
`f80877904496bd8e2ed594fa642b914592f43ea64ad6495dd5ff645198905be7`;
the frozen file remains
`46413004f331815f4646d3df29eff9c3e2fc8ed5b2ee80ef7738d650111a1cac`.
The pinned compiler built the affected module and the full 933-job
standalone project. Comparator's Lean kernel accepted the changed export,
but the bundled NanoDa again exited 134 with a worker stack overflow.
The 8 GB guarded run peaked at 5,456,572,416 bytes without OOM. A smaller
export rooted at `run_bound` first overflowed at `row_correct`; that
boundary differs from the frozen full export's boundary and cannot be
used to identify a defective mathematical lemma. The unpromoted trial
source and raw diagnostics are retained locally under ignored
`tmp/bfs-palomar-170/refactor-174/` and
`tmp/bfs-palomar-170/PaperFirstHitPass-smallarith-174.lean`. No proof
source or old verification receipt was changed by the experiment.

## Local submission candidates

The ordinary and LexBFS source-only archives were extracted into separate
ignored local Git repositories under `tmp/bfs-palomar-candidates-175/`.
Each contains the exact archived proof sources plus its matching
`formalization.yaml` review draft. The manifest hashes, Lean headers and
line limits, Challenge limits, absence of manuscript and binary assets,
and the pinned v0.4 metadata schema were checked before the local commits.
The current ordinary candidate has 518 committed files and local commit
`441c3f6e936be57b68e4d7a325c392e7391c730a`. The LexBFS candidate has
1,024 files and local commit `a3f7b97a58284bf1d5a569bb6043689338365b5d`.
The update checked the exact Git blobs for all 516 ordinary and 1,022 LexBFS
ZIP members, plus the staged metadata and workflow in both trees.
The largest Lean files have 828 and 790 physical lines.
The Challenges have 384 lines / 18,447 bytes and 242 lines / 10,109 bytes.
Neither candidate has a remote. Each includes the same manual-only
[Palomar workflow template](formal/palomar/candidate-preflight-workflow.yml),
pinned to PalomarSubmission commit
`14aa8d6b3c2f14a8540605e37144560b9a00e7e7`. Its default full mode
would run the official verifier after a public push and manual dispatch;
it has not run. These are staging commits, not Palomar submission pins.
Their metadata still needs the corrected public paper versions, and the
proof repositories must be published at final immutable commits before a
registry submission. The independent human referee, hosted CI and
protected LexBFS checker disposition also remain open.
[Current local staging receipt](formal/palomar/candidate-staging-213.json).
The [round 175 receipt](formal/palomar/candidate-staging-175.json) records the
earlier staging commits.

The five LexBFS tables in the corrected manuscript reproduced from the
frozen raw campaign. The verifier checked 443 raw files, all nine timing
source hashes and the adversarial summary.
[Benchmark reproduction receipt](verification/paper_benchmark_reproduction_170.json)

Both local metadata drafts pass the v0.4 schema, cover every selected
theorem and describe the roles reported in the corrected manuscripts.
The ordinary draft cites arXiv v1 as the predecessor of the corrected
version. Filling the corrected versioned source references, pinning the
public artifact and recording the independent human referee remain
publication steps.

The two workflow input steps passed from clean local sparse checkouts of
their exact committed configuration. The ordinary step checked its frozen
503-module manifest. The LexBFS step produced the source archive accepted
by the fresh 1,006-module replay. Hosted GitHub Actions execution remains a
release check.
[Local CI input receipt](formal/palomar/ci-input-check-170.json)

## arXiv source handoff

The ignored paper folder now holds two minimal source ZIPs. The ordinary
correction archive is `bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source.zip`
(SHA-256 `0c707994f58d47e846481cccd76b6750cc73d57e8ab7e253a35905018d29d99c`,
427,933 bytes). Its seven members are the top-level TeX, bibliography,
matching BBL, three PNG figures and `00README.json`. The LexBFS review
archive is `bfs_paper/dynlexbfs-arxiv-source-review.zip` (SHA-256
`b4f9ab3c8a1839d463444e6ac0b48df6448de55ab734d7c131ee7f81b61eac3a`,
48,923 bytes). Its nine members are the top-level TeX, bibliography,
matching BBL, five table-row TeX inputs and `00README.json`. Neither ZIP
contains a PDF, Lean source, build log or review metadata. Both are private
local handoffs, outside the tracked publication tree.

Every archived source used by the fresh manuscript builds matched the
recorded input hash; all ZIP members passed round-trip SHA-256 checks. The
ordinary 14-page and LexBFS 31-page review PDFs retained their recorded
hashes, and title, algorithm and references pages were visually inspected.
The ZIPs were not independently compiled after packaging. The author still
needs to upload the correction, inspect arXiv's generated PDF and pin its
public version. The LexBFS manuscript explicitly labels its artifact local
review only; its source ZIP should remain a review handoff until a public
artifact pin is set. No upload, push or hosted workflow dispatch occurred.
[arXiv handoff receipt](formal/palomar/arxiv-source-handoff-176.json)

The pinned rc3 bundled NanoDa binary was inspected read-only on `.111`.
Its verified SHA-256 remained
`8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8`.
A literal byte search found `num_threads` but no `stack_size_bytes` field
name. This does not prove the parser's behavior, but it gives no basis for
spending another guarded replay on a config-field workaround that worked
only in the newer released checker. The protected Palomar disposition is
still pending; no proof source, checker configuration or receipt was
relabeled. [Read-only diagnostic](formal/palomar/lexbfs/nanoda-rc3-stack-scan-176.json)

## Clean arXiv ZIP rebuild

Both private source ZIPs were extracted into fresh local build directories
and compiled with installed MiKTeX 26.5, with its package installer disabled.
Each build ran PDFLaTeX three times and BibTeX once. The generated BBL was
byte-for-byte identical to the BBL included in its ZIP. The ordinary build
produced 14 pages and the LexBFS build 31 pages, with no unresolved
reference, overfull-box or BibTeX warnings. Every page's extracted text and
72-dpi raster matched the corresponding fresh, visually reviewed PDF.
The new PDF SHA-256 values are
`4d77e2c0fecec2211841f007c27e22721a46927f422f9b03642069d1211cfa24`
for ordinary BFS and
`99aca8f10865105eef543c7a7fe9751cc8877e080e4a35ecaebdc797bae9c9fd`
for LexBFS. The rebuilt PDFs and compiler logs remain in the ignored paper
folder, while the extracted build trees were removed after recording their
hashes. This validates the local ZIPs; it does not substitute for reviewing
arXiv's generated PDFs after upload.
[Clean ZIP build receipt](formal/palomar/arxiv-zip-rebuild-177.json)

## Pinned checker proof-term trial

One additional bounded source trial moved the existing proof of
`DynamicLexBFS.PaperFirstHitPass.run_bound` into a private theorem and made
the public theorem a one-line wrapper. The public statement was
byte-identical to the frozen source (statement SHA-256
`b90ce0ffe008da65acb9c5a3273cdd2aad0b837c6d42283577a4be6b42ab2123`).
The isolated Lean 4.35.0-rc3 project rebuilt all 933 Comparator jobs, and
Lean's kernel accepted its exact exported solution. The pinned bundled
NanoDa exited 134 after a worker stack overflow. Its guarded 8 GB run
peaked at 5,782,249,472 bytes with zero OOM events. This test does not
identify a defective lemma or a mathematical rejection. The changed file
was not promoted, its source and raw receipt were retrieved locally under
ignored `tmp/bfs-palomar-177/evidence/`, and the 581 MB isolated server
folder was removed after hash verification. The original source archive and
Palomar candidates remain unchanged.
[Trial receipt](formal/palomar/lexbfs/nanoda-proof-wrapper-177.json) ·
[Comparator transcript](formal/palomar/lexbfs/nanoda-proof-wrapper-177.log)

A [Palomar checker handoff draft](formal/palomar/lexbfs/REGISTRY_CHECKER_HANDOFF_DRAFT.md)
collects the exact source/export hashes, the accepted independent replay and
the failed protected-checker diagnostics. It has not been sent or used to
claim registry acceptance.

The ignored [human-referee brief](../bfs_paper/palomar_review_metadata/REVIEWER_BRIEF.md)
now points to the corrected PDFs, exact claim maps, newly rebuilt source
ZIPs, and current kernel evidence. Its local links and the clean, remote-free
proof candidate commits were checked. This is a prepared handoff, not an
independent review or a public artifact pin.
[Referee handoff receipt](formal/palomar/referee-handoff-178.json)

An isolated [Lean 4.37 compatibility trial](formal/palomar/lexbfs/lean437-compatibility-trial-179.json)
tested the official newer toolchain against the frozen LexBFS candidate. The
unchanged project failed compilation in `PaperRecordingWordStep` and
`PaperReclaimMean`. Four proof-only compatibility edits advanced the build to
`PaperBoundarySurgeryMean`, which failed before either kernel ran. The 4.37
toolchain's bundled NanoDa has the same SHA-256 as the checker whose default
stack overflowed on the exact frozen export in round 172. This trial did not
establish a kernel result for a changed export, so the verified 4.35.0-rc3
candidate remains the submission source. All trial logs, receipts, source
edits and final manifest were recovered locally with matching hashes, and
the exact isolated server folder was removed.

The [round 180 arXiv audit receipt](formal/palomar/arxiv-submission-audit-180.json)
binds a fresh private audit of both exact source ZIPs. Each ZIP compiled in
three extracted-archive LaTeX-only runs, with no bibliography processor;
the resulting page text and 72-dpi pixels matched every page of the prior
full-source ZIP rebuild. The auditor's flags on the arXiv-supported
`00README.json` controls and on colon-backslash math were identified as
false positives. Real publication gates remain: the ordinary canonical
metadata block, final author and rights facts, fresh citation and novelty
checks, and exact public artifact pins. The corrected ordinary arXiv record
still has no public v2 as of 2026-11-25. The ZIPs and proof sources were not
modified by this audit.

## Ordinary arXiv citation correction

The ordinary manuscript's nine cited works were checked against primary
publisher records or author-hosted papers at each of the nine citation
commands. This found two substantive related-work defects: the Bernstein
et al. result was restricted too narrowly to fixed deletion sequences, and
the Franciosa et al. paragraph asserted internal star-structure and
comparative-scanning details not supported by the accessible primary
record. The ordinary paper now states the published semi-dynamic time and
space bounds directly, describes the randomized adversary accurately,
removes broad priority language, and narrows its LexBFS open question to
asymptotic improvement through partition refinement. The original ZIP is
retained unchanged; the new private candidate is source-hashed separately.

A single canonical TeX metadata block now supplies the paste-ready
852-character abstract and the current 13-page, 3-figure, 4-algorithm
Comments. Author-controlled fields are explicitly pending. The corrected
seven-member ZIP passed two clean extracted builds: three PDFLaTeX-only
shipping runs, and a three-PDFLaTeX/one-BibTeX full-source run. The BBL was
byte-identical; all 13 page texts and 72-dpi pixels agreed between builds;
no unresolved references, box warnings or BibTeX warnings appeared. The
new layout was inspected visually. The recovered static auditor's remaining
substantive flags are the missing exact public artifact pin and AI model
designation confirmation. The ordinary global novelty check, LexBFS current
citation check, author rights decisions, Palomar protected checker and
independent human referee remain open. No Lean proof source changed and no
old verification receipt was relabeled.
[Round 181 correction receipt](formal/palomar/ordinary-arxiv-citation-correction-181.json)

## LexBFS checker induction study

Three bounded source trials tested whether the pinned NanoDa stack overflow
could be cleared by restructuring the proof of
`PaperFirstHitPass.run_bound` without changing its public statement. A
private same-statement wrapper only moved the first failing declaration to
the private proof. Splitting out the cons case produced a helper that
NanoDa checked successfully, while the remaining induction theorem still
overflowed. Moving that induction under an explicit state quantifier also
overflowed at the new helper. All three changed exports passed Lean's
kernel, were built under the 8 GB no-swap `.111` guard, and had no OOM event.
The isolated server folders were removed after selected sources, logs and
receipts were recovered locally. The three small source patches apply to
the frozen file and are retained only as reproducible diagnostics; no
trial was promoted to the paper proof. The protected Palomar checker gate
remains open and calls for maintainer disposition or a further substantial
proof-structure change, not a relabeled Lean receipt.
[Source-bound induction-study receipt](formal/palomar/lexbfs/nanoda-induction-study-182-184.json)

## November citation and frontier corrections

The private LexBFS manuscript now attributes the ordered slice decomposition
only to Corneil et al. 2024v4; the Dusart--Habib citation remains with its
multi-sweep cocomparability claim. It also separates Corneil's applications
survey from the interval-recognition example. A current paper-only ledger
reviews all 45 visible citation commands and 22 works, distinguishing
primary sources reopened on 2026-11-25 from the earlier carried field audit.
The revised nine-member source ZIP passed clean extracted shipping and
full-source builds, with a fresh byte-identical BBL and matching text and
72-dpi pixels on all 31 pages. The original ZIP and all Lean sources remain
unchanged. The current source ZIP and private audit are hash-bound by the
[round 185 citation receipt](formal/palomar/lexbfs-arxiv-citation-correction-185.json).

The ordinary manuscript now cites Khan, Verma and Lohiya's October 2026
prediction-model BFS preprint with its assumptions and output stated
narrowly. The updated ten-work occurrence and frontier ledger is private in
the ignored paper folder. A new seven-member source ZIP passed both clean
build paths; its fresh BBL matched the shipped one, and all 13 page texts
and pixels agreed. This is a literature-context correction, not a new
mathematical or Lean result. The preceding ordinary ZIP is preserved.
[Round 186 frontier receipt](formal/palomar/ordinary-arxiv-frontier-correction-186.json)

## Upstream NanoDa PR and issue #61 trial

The upstream PR review confirmed that #59 closed the general #55 report,
#78 made worker stacks configurable, and open #71 addresses a separate
`infer_let` path. Our direct test already showed that #71 alone does not
clear the frozen full LexBFS export. A new bounded `.111` trial applied the
one-branch `Nat.succ` free-variable guard proposed in open issue #61 to
current NanoDa master. The patched checker accepted the **unchanged**
229,102,319-byte frozen export with 15,617 checked declarations and zero
typechecker errors at its default stack, under an 8 GB no-swap scope with
a 1,386,086,400-byte peak. The patch, binary, config, input and log hashes
are bound in the [round 195 receipt](formal/palomar/lexbfs/nanoda-succ-guard-195.json).
All 16 retrieved evidence files matched their manifest; the isolated
server trial was removed. This identifies a concrete checker remedy for
maintainer review. It is not a protected Palomar pass and changes neither
the pinned rc3 source nor any manuscript claim.

## Pinned NanoDa proof-shape diagnostic

One bounded same-statement LexBFS `run_bound` trial factored its arithmetic
induction step into a helper. All 408 source modules and the new theorem
compiled on pinned Lean 4.35.0-rc3 and passed a fresh imported Lean kernel
check. The rc3-bundled NanoDa still overflowed on the resulting compact
export, exit 134 without OOM. The [round 198 receipt](formal/palomar/lexbfs/nanoda-factored-cost-198.json)
binds the alternate source, exact export, checker and resource logs. The
frozen proof was not changed. Palomar's separate #193 crash issue remains
open. PRs #196, #199 and #200 were closed without merging on 2026-11-26.
The newly merged operator-only AWS memory profile does not increase the
bundled NanoDa worker stack. The protected LexBFS gate remains open; the
[checker handoff](formal/palomar/lexbfs/REGISTRY_CHECKER_HANDOFF_DRAFT.md)
records the current upstream state.

## LexBFS manuscript prose cleanup

The private LexBFS manuscript's slice-tree definition now states the
specific linear-time leaf-attachment conversion without calling it
"trivial." A new nine-member arXiv source ZIP changes only `dynlexbfs.tex`;
the prior ZIP and its frozen citation audit remain intact. Three clean
shipping PDFLaTeX runs and a PDFLaTeX/BibTeX full build produced matching
text and 72-dpi pixels on all 31 pages, with a byte-identical BBL. Relative
to the preceding PDF only page 11 changed, and its layout was inspected
visually. The current private referee brief has 22 valid local links and
points to the new source ZIP and PDF. The
[round 196 receipt](formal/palomar/lexbfs-arxiv-prose-cleanup-196.json)
records their hashes and the remaining release gates. No Lean proof or
mathematical claim changed; the unavailable latest auditor ZIPs were not
claimed to have been rerun.

## Round 202 source-only checker trial

A different proof decomposition replaced the stateful `run_bound` induction
with an actual-run-to-numeric-budget proof and a separate budget-to-paper-bound
proof. The public theorem statement and algorithm stayed identical. The
[source-bound receipt](formal/palomar/lexbfs/nanoda-runbudget-202.json)
records a warning-free 408-module Lean 4.35.0-rc3 build and default-kernel
acceptance of its compact export. The pinned NanoDa again overflowed at the
default stack with no OOM event. The alternative remains isolated and was
not promoted; the protected checker gate is unchanged. The exact evidence
was recovered locally and the isolated `.111` folder was removed.

Current publication gates: exact public release/tag/commit for the code and
Lean proofs, author-controlled metadata and rights, a protected Palomar
NanoDa disposition for LexBFS, an independent graph-algorithms referee, and
the author's final arXiv web actions. The literature searches are bounded;
they support the manuscripts' cautious wording, not a global priority
certificate. Neither new paper candidate is marked submission-ready, and
no push, hosted CI dispatch or arXiv upload occurred in these rounds.
