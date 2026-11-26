# BFS reference corrections and limits, 2026-10-27

These are source-supported editorial corrections, not new Lean proof credit.
R18 and all whole-paper gates remain open. Original TeX/BibTeX/bbl inputs and
each clean intermediate build are preserved. Build reports distinguish hashes,
input copies, regenerated bibliography and unapproved PDF output.

- The Demetrescu--Italiano entry combined the correct survey title/authors with
  an unverified Springer chapter, pages and DOI. Both the
  [publisher](https://www.sciencedirect.com/science/article/pii/S1570866705000602)
  and DOI registrant identify the matching article as *Journal of Discrete
  Algorithms*4(3),353-383,2006, DOI10.1016/j.jda.2005.12.003. That exact article
  replaces the entry. Its survey abstract supports the general path/closure
  context. An unverified claim about higher-level use of explicit BFS ordering
  was removed; it is not inferred from that abstract.
- The [Henzinger--Krinninger--Nanongkai author abstract](https://arxiv.org/abs/1504.07959v2)
  distinguishes SSR from approximate SSSP, and links its STOC2014 precursor.
  The BFS introduction now explicitly says approximate shortest paths.
- The original [Even--Shiloach abstract at the coauthor's research institution](https://research.ibm.com/publications/an-on-line-edge-deletion-problem)
  concerns undirected connectivity. The manuscript now distinguishes that
  origin from the directed SSR adaptation described by Henzinger et al.
  The printed first page in the university-hosted original supports the
  existing Even-then-Shiloach author order. Crossref reverses that order;
  the registry alone was not used to overwrite the printed ordering.
- The [Bernstein--Probst--Wulff-Nilsen preprint](https://arxiv.org/pdf/1901.03615v2),
  Theorem1.1, gives expected near-linear decremental SCC/SSR bounds and states
  its randomization model. The new sentence restricts to fixed deletion
  sequences. The [journal issue record](https://epubs.siam.org/doi/10.1137/20M1312149)
  identifies52(2),STOC19-128--155,2023. Online publication was2021; the failed
  initial date check and corrected distinction are preserved. This related
  work does not prove maintenance of this paper's explicit BFS numbering.
- The BFS definition now says vertices are reachable **from** the root.
  The previous direction was reversed in prose. The distance definition,
  subsequent mathematics, theorem statements and algorithm text are unchanged;
  the build helper checks equality of the complete normalized source tail.

R18_primary_reference_metadata_583.json records the DOI metadata checks,
including the original chapter-DOI404. A404 alone was not treated as a
nonexistence proof. Title/author/venue/page agreement identifies the replacement.
The additional paper's DOI fields are retained in R18_bfs_literature_scope_583.json.

Chechik et al.'s publisher metadata matches the existing authors, title,
FOCS2016,315-324 and DOI10.1109/FOCS.2016.42. Its primary paper abstract describes
randomized directed SSR/SCC algorithms; the manuscript now says randomized.
Full occurrence-level support, historical/novelty review, final author facts,
remaining reference checks and extracted-upload build/audits are still required.
