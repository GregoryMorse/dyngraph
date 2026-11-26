# Scoped foundational citation review, 2026-10-27

R18 remains OPEN. This checks the occurrences below, not every citation,
novelty, directed-variant correctness, dynamic complexity or final readiness.
Author-version PDFs were read visually; they are not assumed byte-identical
to publisher versions. Their source/conversion hashes and access paths are in
R18_foundational_primary_sources_580.json. Full papers remain in ignored tmp;
they are not redistributed in the repository.

## Corneil and Krueger

The [publisher record](https://epubs.siam.org/doi/10.1137/050623498) matches
the manuscript's title, journal, volume22, issue4, pages1259-1276 and year2008.
The [author-linked source](https://www.cs.toronto.edu/~krueger/papers/unified.ps)
was converted locally. Its PDF page2 explicitly describes the LexBFS
four-point characterization: the required earlier witness is adjacent to the
middle vertex and nonadjacent to the last vertex. PDF page6, Section2.3,
gives the classical undirected labeling algorithm. This supports the
classical characterization citations at dynlexbfs.tex lines102-103 and243-244.
It does not establish this paper's rooted directed variant or dynamic replay;
those need the paper's own proofs and fidelity checks.

## Habib, McConnell, Paul and Viennot

The [publisher record](https://www.sciencedirect.com/science/article/pii/S0304397597002417)
matches the title, TCS234(1-2), pages59-84, year2000 and
DOI10.1016/S0304-3975(97)00241-7. The
[author-linked source](https://www.cs.colostate.edu/~rmm/lexbfs.ps), PDF page4,
describes refinement linear in the pivot subset: one doubly linked element
list, interval classes with endpoint pointers, element-to-class pointers and
a doubly linked class list. Section3 on that page gives linear-time LexBFS.
This supports lines100-101, the implementation description at241-242, and
the representation basis at1095-1098. The directed restriction at379-382 and
the added dictionaries require this paper's own analysis. The source was not
used to verify dictionary expectations. The grouped applications citation at97
is not fully discharged by this scoped review.

The earlier priority phrase at241-242 was changed to say an implementation is
described in the source. No historical priority conclusion was established.
The original manuscript is preserved; the narrow edit and fresh build are
recorded in R18_lex_attribution_build_583.json. No theorem or runtime changed.

## Remaining gate

Audit every remaining occurrence against the exact claim, resolve broader
application attribution, check all bibliographic fields, update current source
pins, inspect affected rendered pages, and perform the final live-policy,
novelty, source/ZIP/PDF, public-artifact and author-confirmation audits. None of
these citation checks constitutes an independent referee or Lean proof result.
