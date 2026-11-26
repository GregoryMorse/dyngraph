# Preliminary source audit, 2026-10-27 — NOT READY

This is a mechanical source/citation-inventory check during proof audit 580,
not the final arXiv/VibeMathed audit, an independent referee review, a citation
claim-support audit, a mathematical correctness finding or a Lean result.
R18 and every remaining full-paper gate stay open.

The recovered user-supplied arXiv auditor was run under the existing local
memory guard on explicit staging copies. Its source was not modified. The
VibeMathed skill was read for scope discipline; no eligibility, contribution
tier, verification tier or form value was decided or submitted.

## Inputs and mechanical evidence

| Input | SHA-256 / evidence |
| --- | --- |
| LexBFS current TeX | `49344d119770ea065d9da365a95466b48aa7991757944debccba1e81b9e8d948` |
| Revised BFS before disclosure | `2c209b8e487dfa8bed7d9752e7400af8d06d2f1d104cd50102593ae1910e4c0e` |
| Revised BFS after disclosure | `325081583a93071ec1b25b3c5d6831572d1a245d1f7bfb3b48e2cf728121bc3b` |
| Lex static report | `R18_lex_static_preflight_580.json` |
| BFS original static report | `R18_bfs_static_preflight_580.json` |
| BFS clean post-disclosure report | `R18_bfs_static_preflight_disclosure_580.json` |
| Preserved editorial change | `bfs_revision_disclosure_2026-10-27.json` and its before-source snapshot |

**STRICT PUBLICATION DEFAULT / NOTE / citation keys:** LexBFS has 22 distinct
cited keys, 22 BibTeX entries and 22 `.bbl` entries. Pairwise cited/BibTeX and
cited/`.bbl` differences are empty; missing and duplicate key inventories are
empty. Revised BFS has 8 cited keys and 8 BibTeX entries with an empty set
difference, no missing or duplicate keys, and no `.bbl` yet. These independent
key comparisons do not verify bibliographic field accuracy or support for any
nearby scientific claim. Those checks remain required for every occurrence.

## Adjudicated scanner findings

| Basis / severity | Location | Evidence and disposition | Author confirmation |
| --- | --- | --- | --- |
| STRICT PUBLICATION DEFAULT / NOTE | Lex lines 1419, 1421, 1641; BFS lines 347, 611 | Five `SOURCE_HYGIENE` findings are false positives. The path regex matches mathematical `v:\sigma` and dictionary notation `x:\{y\}`. These are TeX expressions, not machine-local paths. No mathematics was changed to satisfy the scanner. | None for retaining the expressions. |
| STRICT PUBLICATION DEFAULT / NOTE | Revised BFS visible AI section | `AI_MODEL_GENERIC` is a pattern-recognition limitation: the named provider/model is OpenAI Astra, with Extra High mode and Codex interface, using the user's supplied attribution. This is not generic vendor-only wording. Model provenance is user-supplied, not independently established by this scan; full historical model/role inventory remains open. | Confirm complete inventory at final author review; no new model name inferred. |
| STRICT PUBLICATION DEFAULT / NOTE | Post-disclosure staging | An owned diagnostic `static.log` was initially written inside staging, causing `GENERATED_FILE`. It was moved outside and the check rerun. The initial report is preserved as `R18_bfs_static_preflight_disclosure_with_staging_log_580.json`; the clean report has no generated-file finding. | None. |

## Actual preparation work and remaining findings

**ARXIV POLICY / NOTE / visible AI use:** A narrow disclosure of the known
current-revision role was added to revised BFS: OpenAI Astra, Extra High
reasoning, Codex interface, assisting mathematical corrections, manuscript
revision and Lean formalization. It preserves the distinction between internal
AI review and independent human review and says whole-algorithm proof obligations
remain open. No authorship, affiliation, consent or human-responsibility fact was
invented or changed. The previous source is preserved and both input pins and
the 112-row ledger revalidated. The full historical AI inventory and final author
review remain outstanding.

**STRICT PUBLICATION DEFAULT / BLOCKER / public artifact:** LexBFS still lacks
the final public GitHub location and immutable release/tag/commit in its visible
artifact paragraph, Comments and metadata. Its current local-review status is
not a public-artifact claim. Do not fabricate a URL or pin or publish before the
final artifact work. Required action: prepare and verify the exact public pinned
artifact and reconcile every promise with its contents. Final release/publication
actions remain separate from this source audit.

**STRICT PUBLICATION DEFAULT / BLOCKER / bibliography build:** Revised BFS needs
a regenerated matching `dynamicbfs.bbl`. LexBFS's existing `.bbl` still requires
a clean regeneration and byte comparison. The current shell did not resolve
`pdflatex`, `bibtex` or `pdftotext` on PATH; that is not proof that no installation
exists elsewhere. No PDF build, layout check, shipping build or `.bbl`
freshness claim is made here. arXiv itself accepts `.bib` processing or a supplied
`.bbl`; requiring both and comparing build paths is the stricter local default.

**GREGORY PREFERENCE / BLOCKER / canonical metadata:** Revised BFS has no
canonical metadata region. Its final metadata must be prepared from the actual
final PDF and confirmed author facts. Do not guess license, current affiliations,
consent, publication status, AI inventory, page count or final artifact pin.

**STRICT PUBLICATION DEFAULT / BLOCKER / metadata content:** The revised BFS
Comments must eventually record its final object counts, and the metadata must
repeat the visible AI disclosure. The source scan currently finds 3 figure
environments and 4 algorithm environments; these are not verified final-PDF
counts. This check does not supply final paste-ready metadata.

**STRICT PUBLICATION DEFAULT / WARNING / scientific support:** Dedicated
primary-source citation-field and occurrence-support checks, novelty/frontier
review, human graph-algorithms referee review and exact theorem-to-paper fidelity
are still required. The scanner's 52 Lex and 15 BFS novelty-pattern occurrences
are leads, not counts of unsupported novelty claims. The formal development
remains unfinished; no coverage or proof-completion status is promoted here.

## Live policy provenance

Relevant official pages were opened on 2026-10-27:

- [arXiv TeX and bibliography processing](https://info.arxiv.org/help/submit_tex.html): `.bib` processing is supported; a supplied `.bbl` must match the main TeX basename.
- [arXiv format requirements](https://info.arxiv.org/help/policies/format_requirements.html): complete references and public-repository resolution for supplied code/data links.
- [arXiv AI-use policy](https://info.arxiv.org/help/moderation/index.html): significant text-generative-tool use is reported in the work; human authors retain responsibility.
- [arXiv reference/version syntax](https://info.arxiv.org/help/faq/references.html): a version suffix identifies the intended arXiv version.

These policy checks do not replace the full final live-policy, category,
license, extracted-ZIP, PDF, checksum, source/CI and artifact audits. No upload,
submission, public release or external message occurred.
