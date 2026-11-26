# R01 claim sweep

Target: the published version (journal TeX `source/journal_tex/icaiincreachsccfullpaperfinal.tex`,
page numbers from `source/published/88_106.layout.txt`). Date: 2026-10-12. Evidence level: audit.

## Method

1. `tools/quotes.py` reduces TeX and quotes to lower-case alphanumerics after dropping typesetting
   commands and relation symbols (`\gets`, `\setminus`, `\wedge`, `<-`, `!=`, ...), so a quote is
   matched on its words and variable names. A quote may join fragments with ` ... `; every fragment
   must occur in the TeX. `tools/plan_tool.py --check` now enforces this for every claim, and also
   requires a page (except the three `IMP-*` claims, which are implicit) and a Lean target.
2. `tools/pagescan.py` checks each page against the published PDF text for every fragment of at
   least 25 normalized characters that occurs in the PDF text (prose; fragments with math symbols
   usually do not match and were checked by hand).
3. `tools/coverage.py` splits the body of the TeX (Introduction to Appendix C, excluding algorithm,
   figure, table and bibliography blocks) into 233 sentences and lists those that no claim fragment
   touches (a shared 20-character window counts as touching). Every listed sentence was read.
4. Algorithm lines were checked against the printed numbering (Algorithm 1: lines 1-17,
   Algorithm 2: lines 1-25).

## Results

- 34 of the 130 quotes did not occur in the TeX (paraphrases and ASCII renderings). All 34 were
  rewritten as exact fragments; their IDs, classes and rounds are unchanged.
- 8 page numbers were wrong and were corrected from the PDF text: ALG-12 and ALG-13 (92 -> 93),
  COR-4 and COR-5 (95 -> 96), COR-16 (96 -> 97), COR-27 (97 -> 98), COR-28 (97 -> 98),
  CON-1 (99 -> 100, with the quote now a real sentence of Section 6).
  APA-2 was moved from 103 to 102; its second fragment ("The digraph with edge (5, 3) added",
  a figure caption) is on 103. EXP-7 starts on 98 and ends on 99.
- IMP-2 now quotes the printed "remove some v from P" (page 94); IMP-3 quotes the sentence about the
  released implementation (page 98).
- 27 claims were added (no renumbering): INT-14..17, REL-17..23, ALG-21..24, COR-30..32, EXP-7..8,
  CON-2..3, APB-14..16, APC-7, A2-8. Total 157 claims.
  - A2-8 closes a gap: Algorithm 2 line 4 had no claim.
  - ALG-21 (unmerge needs a complete class), ALG-23 (successor reach decides every query) and
    ALG-24 (deletion recomputation) are new mathematical claims; ALG-21 and ALG-23 are linked to E07
    and E09.

## Decisions on sentences left without a claim

Reviewed one by one; none carries a formalizable statement that is not already covered.

| Where | Sentences | Decision |
|---|---|---|
| 1 (L83) | definition of trivial SCC (second form); "m <= n^2" follow-up | covered by INT-4 (the printed form is E08) and INT-7 |
| 2 (L92-L102) | description of Tarjan, Nuutila, Purdom, Pearce, Haeupler, ES-tree, King, Sankowski | bounds are in REL-1..14, structural remarks in REL-17..21 (CITED, R07) |
| 2 (L98) | DFS-tree speculation; motivation for combining SCC and reachability | REL-22, REL-23 (INFORMAL) |
| 3 (L109, L111) | "Obviously ... at the expense of the decremental one"; "strictly adapting the offline algorithm ... will not be particularly beneficial" | ALG-22 (INFORMAL); the second is a design remark |
| 3 (L119-L121) | roots may differ from the offline ones; decremental pre-construction of reachability; DFS reverse postorder | INT-6/ALG-10, ALG-24, ALG-14 |
| 3 (L123, L142, L152, L244) | "three data structures", "a few convenience dictionaries", overviews of the algorithms, pointers to the appendices | no content beyond ALG-16..20, A1-*, A2-* |
| 4 (L248-L262) | self-loop prose; "straight-forward formal proofs"; Nuutila with a single SCC; sparse/dense remarks; hash table versus tree | COR-1..5, COR-30..32, COR-24 |
| 5 (L270, L616-L622) | rerun instructions, extraction, results | EXP-2, EXP-3, EXP-7, EXP-8 (EMPIRICAL, R08) |
| 6 (L625-L631) | outlook | CON-1..3 (INFORMAL) |
| Ack (L636-L639) | funding statement | out of scope |
| A (L647) | "Consider the graph in Figure ..." and the figure pointers | APA-1..7 |
| B (L670-L680) | single-source batching, thresholds, intermixed batching | APB-1..16 |
| C (L776-L778) | experimental design remarks | APC-4, APC-6, APC-7 |

## Notes for later rounds

- The printed line numbers are the ones in the published PDF (Algorithm 1: 1-17, Algorithm 2: 1-25);
  the line numbers in the TeX differ because several `\State` lines are single printed lines.
- The text of Section 4 (line 256) analyses a `reachFrom` dictionary, which is what the released
  `sccreach.py` implements and Algorithm 2 does not (E12, E13). Per the user's instruction of
  2026-10-12, the code is the ground truth for the authors' intent; corrected algorithms keep the
  printed structure and change as little as possible (see `AGENTS.md`, Fidelity policy).
- The quote check is a containment test on normalized text; it proves that the words occur, not that
  a quote is the best anchor for its claim. R43 and R47 review the claim wording itself.
