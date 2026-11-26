# BFS evidence and workspace hygiene

- Governing paper-proof scope (user correction, 2026-11-09): formalize the
  manuscripts' mathematical concepts, pseudocode correctness, invariants,
  termination and stated time/space bounds under an explicit standard
  computational model. Start with `COMPLETION_PLAN.md` and
  `PAPER_PROOF_SCOPE.json`; these supersede the old C01-C10/backend work cards
  as paper-completion requirements. The old cards and receipts are historical
  supporting material, not permission to expand the scope.
- Do not verify Python syntax/interpreter behavior, ABI, compiler-generated
  code, host-language packaging or concrete runtime allocation without separate
  authorization. Do not make those tasks prerequisites for paper verification.
  Mathematical data-structure representation, operation costs, dictionary
  probability laws, reclamation and model-level space remain necessary wherever
  the paper's bounds depend on them. Never assume the desired output, invariant,
  termination, total complexity bound or unproved scan multiplicity.
- Every major proof task must name its paper claim IDs or a necessary dependency
  of named claims, its target statement/model, exact missing proof and acceptance
  evidence. Reuse existing lower-level results only when this discharges that
  task. No automatic prerequisite follows from having built a lower layer.
- Completion-boundary enforcement (2026-11-16): consult
  `PAPER_TASK_BOUNDARY.json` before extending a concrete word/dictionary/native
  encoding. Prove the paper pseudocode in the explicit standard model; a
  second implementation of an already justified primitive is not a completion
  gate. New concrete refinement work needs a named mathematical gap and an
  explanation of why the existing operation law does not discharge it. Keep
  genuine traversal, scratch lifetime, expectation and model-space obligations.
- Apply the author's scope correction to active work cards as well as the
  top-level plan. A frozen theorem target does not make a particular supporting
  implementation compulsory. Before a major task, identify the paper claim or
  necessary dependency, actual pseudocode, precise missing result, model/laws
  reused and acceptance evidence. Prefer a footprint/lifetime lemma for an
  existing justified ADT over a second field-by-field implementation. Prove
  the algorithm's occupancy, traversal and release facts; do not assume its
  desired invariant, termination, visit budget or total time/space bound.
- Respect explicit proof pauses. The user resumed the active mathematical
  paper-proof goal on 2026-11-13. Follow the current paper queue and its checked
  graph core; this does not resume historical CPU/ABI/backend agents. Cleanup
  alone is not proof resumption or permission to fetch server checkpoints.
- During storage cleanup, keep every Lean source and active draft. Manuscripts,
  revisions and paper-only assets belong in the ignored `bfs_paper/` folder;
  the 2026-11-08 publication cleanup moved legacy BFS evidence copies into
  `bfs_paper/private_history/` with byte/hash preservation receipts. Never
  include those assets in a public supplement or recovery archive.
  Never change an old receipt, source key or hash to make
  cleanup or a verification result appear stronger.
- Historical audit bundles and failed-run copies belong in reachable Git
  evidence storage, indexed by exact path, blob, size and SHA-256. Do not leave
  a full source/object/results ZIP for every old attempt in the working folder.
- Retire old run copies after an accepted delivery or a six-attempt card.
  Keep the current accepted source/cache, the current component's first source
  freeze and its latest working run. Preserve all other evidence through the
  verified storage index; see `formal/history/README.md` for the three-step
  segment inventory/verification/prune commands. Do not delete unverified bytes.
- The history reader preserves existing verification checks; it is not a
  replacement for a fresh Lean/kernel audit. Close its idle Git reader before
  SSH/SCP operations to keep the existing process quota intact.
- Do not add archiving daemons, checkpoint watchers or polling loops. Do not
  rewrite Git history or remove the recovery tag without first exporting and
  verifying the indexed evidence. Limit cleanup changes to BFS.
