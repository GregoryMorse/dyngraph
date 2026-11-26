"""R07: write audit/citation_audit.json and audit/CITATION_AUDIT.md (data entered by hand from the sources named in each row)."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ACC = "2026-10-13"


def S(url, quote, via="abstract/landing page"):
    return {"url": url, "quote": quote, "via": via, "accessed": ACC}


PEARCE = S("https://doi.org/10.1016/j.ipl.2015.08.010",
           "Tarjan ... required at most v(2+5w) bits ... Nuutila and Soisalon-Soininen reduced this to v(1+4w)",
           "abstract, copied in source/journal_tex/references.bib (PEARCE201647)")

rows = [
    ("REL-1", "verified-secondary",
     "Tarjan 1972: space and time bounded by k1 V + k2 E + k3 (linear); storage v(2+5w) bits as quoted by Pearce 2016.",
     [S("https://collaborate.princeton.edu/en/publications/depth-first-search-and-linear-graph-algorithms/",
        "space and time requirements ... bounded by k1V + k2E + k3"), PEARCE], ""),
    ("REL-2", "verified-secondary",
     "Nuutila and Soisalon-Soininen reduced Tarjan's storage to v(1+4w) bits (via Pearce's abstract); the primary text (IPL 49(1):9-14, 1994) was not accessed.",
     [PEARCE], ""),
    ("REL-3", "imprecise",
     "No accessible source states a worst-case O(n^2) bound for SCC-based transitive closure. Nuutila's thesis abstract says only that worst-case analysis shows the algorithms more efficient than earlier SCC-based ones. Boolean matrix multiplication reduces to transitive closure (Fischer-Meyer 1971, not accessed), so a worst-case O(n^2) bound for dense digraphs is not expected.",
     [S("https://www.cs.hut.fi/~enu/thesis.html", "Worst-case analysis and simulation experiments show that the new algorithms are more efficient")], "E18"),
    ("REL-4", "imprecise",
     "Purdom 1970 (BIT 10:76-94; primary not accessible). A secondary table (AlgoWiki, seen only as a search snippet; the page fetch failed) lists O(V^2+VE) time and O(V^2) space for Purdom's algorithm, not O(n^2).",
     [S("https://algorithm-wiki.csail.mit.edu/wiki/Transitive_Closure", "O(V^2+VE) time, O(V^2) space", "search snippet")], "E18"),
    ("REL-5", "verified-secondary", "Pearce 2016 improves the worst case to v(1+3w) bits.", [PEARCE], ""),
    ("REL-6", "verified",
     "Haeupler et al.: m arc additions handled in O(m^{3/2}) total time; extended to strong components without changing the bounds. The use of Union-Find and the remark about decremental SCCs were not checked.",
     [S("https://arxiv.org/pdf/1105.2397", "handles m arc additions in O(m^{3/2}) time ... extend both algorithms to the maintenance of strong components")], ""),
    ("REL-7", "partially-verified",
     "SODA 2017 abstract: SCCs of G minus e reported in O(n) worst-case time after O(m+n) preprocessing (matches the paper). The LATIN 2018 abstract is about incremental maintenance of strong bridges and articulation points and the SCCs after their removal; 'dominators' and 'hyperloop nesting forest' were not found in the accessible text (full text not read).",
     [S("https://doi.org/10.1137/1.9781611974782.123", "Report in O(n) worst-case time all the strongly connected components of G - e", "abstract copied in references.bib"),
      S("https://arxiv.org/pdf/1802.10189", "incremental algorithms for maintaining ... all connectivity cuts of size one ... and the strongly connected components that result", "search result summary")], ""),
    ("REL-9", "imprecise",
     "Bernstein, Probst Gutenberg, Wulff-Nilsen (STOC 2019): total update time O~(m) (polylog factors hidden), not O(m); previous best for general graphs O~(m sqrt n) (Chechik et al.). Randomization is not stated in the abstract text accessed.",
     [S("https://arxiv.org/abs/1901.03615", "maintains the SCCs ... in total update time O~(m), thus only a polylogarithmic factor from the optimal running time")], "E19"),
    ("REL-10", "verified",
     "Karczmarz and Smulewicz (ESA 2023): randomized algebraic structure, conditionally tight O(n^1.529) worst-case update time; deterministic reduction of dynamic strong connectivity to dynamic reachability.",
     [S("https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2023.68", "conditionally tight O(n^1.529) worst-case update time")], ""),
    ("REL-11", "textbook",
     "Floyd-Warshall O(n^3) time, O(n^2) space: standard textbook result, not audited further. The cited DOI 10.1145/367766.368168 resolves (via the ACM landing page, not fetched) to the ACM Algorithms collection; the closure adaptation is Warshall's.",
     [], ""),
    ("REL-12", "imprecise",
     "A search from every vertex costs O(n(n+m)) = O(n^2+nm); it is quadratic only for m = O(n), not 'reducing it to quadratic' in general.", [], "E18"),
    ("REL-13", "verified-secondary",
     "Even and Shiloach: single-source decremental reachability in O(mn) total update time with O(1) queries (as quoted by Henzinger et al.). The open-problem remark on fully dynamic BFS trees was not checked (Franciosa et al. 2001 not accessed).",
     [S("https://doi.org/10.1145/2591796.2591869", "Even and Shiloach (JACM 1981); it has O(1) query time and O(mn) total update time", "abstract copied in references.bib")], ""),
    ("REL-14", "imprecise",
     "King (FOCS 1999): O(n^2 log n) amortized update (amortized over O(m/n) operations per a survey). Demetrescu-Italiano: O(n^2) amortized update, O(1) query for general digraphs (initialization O(n^3) not checked). Sankowski: O(n^2) worst-case update, O(1) query, randomized with one-sided error (the paper omits 'randomized'). Roditty (SODA 2003, the cited 2008 version): total O(mn + (ins+del) n^2), so initialization O(mn), not O(n^2).",
     [S("https://arxiv.org/pdf/1709.00553", "King: O(n^2 log n) update time (amortized)", "survey, via search summary"),
      S("https://arxiv.org/abs/cs/0104001", "O(n^2) amortized time for updates, while preserving unit worst-case cost for queries", "abstract of the full version"),
      S("https://web.eecs.umich.edu/~pettie/matching/Sankowski-PhD-thesis.pdf", "first fully dynamic transitive closure algorithm ... O(n^2) worst-case update time ... randomized with one-sided error", "thesis abstract, via search summary"),
      S("https://u.cs.biu.ac.il/~liamr/sicomp.pdf", "total running time of O(mn+(ins+del)n^2)", "abstract of the SODA 2003 version, via search summary")], "E19"),
    ("REL-17", "verified-secondary",
     "Tarjan's algorithm: one DFS and a stack of vertices not yet assigned to a component (standard).",
     [S("https://en.wikipedia.org/wiki/Strongly_connected_component", "single pass of depth-first search and maintains a stack of vertices", "encyclopedia")], ""),
    ("REL-18", "unverifiable-access",
     "Description of the two Nuutila-Soisalon-Soininen algorithms and the transitive-closure extension: primary texts not accessed; Nuutila's thesis abstract confirms the extension to transitive closure.",
     [S("https://www.cs.hut.fi/~enu/thesis.html", "two new transitive closure algorithms based on detecting strong components, which use Tarjan's algorithm")], ""),
    ("REL-19", "unverifiable-access",
     "Purdom: SCCs first, then topological order, then closure on the condensation (consistent with AlgoWiki's description); the claim about stacks and an extra topological sort was not checked in the primary text.",
     [S("https://algorithm-wiki.csail.mit.edu/wiki/Transitive_Closure", "reduces to finding the transitive closure of the acyclic graph obtained by merging each SCC", "search snippet")], ""),
    ("REL-20", "verified",
     "Chechik et al. (FOCS 2016): decremental SCC and single-source reachability in O~(m sqrt n) total update time; the paper omits the tilde.",
     [S("https://doi.org/10.1109/FOCS.2016.42", "Decremental Single-Source Reachability and Strongly Connected Components in O~(m sqrt n) Total Update Time", "title, copied in references.bib")], "E19"),
    ("REL-21", "verified-secondary",
     "ES-tree: O(mn) total for single-source decremental (see REL-13); the remarks on additions and on not using ES-trees here are design statements.", [], ""),
    ("INT-13", "consistent",
     "Kusper, Yang, Nagy (AMI 2023): SAT representations of digraphs via strongly connected components (extended resolution); consistent with the one-line use in the paper.",
     [S("https://i-rep.emu.edu.tr/items/ecf42d69-62c7-4c02-b2ab-9002a3dc0a02", "encode a directed graph as a SAT problem ... two strongly connected components", "repository record, via search summary")], ""),
    ("COR-8", "imprecise",
     "With linking by argument order and path compression only, the known worst-case bound is Theta(n + f(1+log_{2+f/n} n)) for f finds (CLRS, as quoted by Wikipedia); the O(m alpha(n)) bound needs union by rank/size (Tarjan-van Leeuwen 1984, whose abstract analyzes variants of path compression). See E07: for the printed algorithms the depth-2 invariant gives O(1) finds regardless.",
     [S("https://en.wikipedia.org/wiki/Disjoint-set_data_structure", "path compression alone ... Theta(n + f(1+log_{2+f/n} n))", "encyclopedia citing CLRS 3rd ed., ch. 21"),
      S("https://collaborate.princeton.edu/en/publications/worst-case-analysis-of-set-union-algorithms/", "analyzes the asymptotic worst-case running time of several variants of path compression", "abstract")], "E07"),
]

out = [{"claim": c, "verdict": v, "finding": f, "sources": s, "errata": e} for c, v, f, s, e in rows]
(ROOT / "audit/citation_audit.json").write_text(json.dumps(out, indent=1, ensure_ascii=False), encoding="utf-8")

md = ["# Citation audit (R07)", "",
      "Evidence level: audit. Accessed 2026-10-13. Paywalled or scanned primary sources were not circumvented; where only an abstract, a copy of the abstract in `source/journal_tex/references.bib`, a survey or a search snippet was available, the verdict says so. Quotes are at most 25 words.", "",
      "Verdicts: `verified` (abstract of the primary source), `verified-secondary` (confirmed through a quotation or survey), `consistent`, `partially-verified`, `imprecise` (the cited source gives a different or more qualified bound), `textbook`, `unverifiable-access`.", "",
      "| Claim | Verdict | Finding | Erratum |", "|---|---|---|---|"]
for r in out:
    md.append(f"| {r['claim']} | {r['verdict']} | {r['finding']} | {r['errata'] or '-'} |")
md += ["", "## Sources", ""]
seen = set()
for r in out:
    for s in r["sources"]:
        if s["url"] not in seen:
            seen.add(s["url"])
            md.append(f"- {s['url']}: \"{s['quote']}\" ({s['via']})")
md += ["", "## Errata decisions", "",
       "- **E07** (literature part): linking by argument order with path compression has no inverse-Ackermann bound; confirmed-audit, together with the R05 computation.",
       "- **E18**: the paper states quadratic worst-case bounds for transitive closure; the accessible sources give O(V^2+VE) for Purdom (secondary) and nothing quadratic for Nuutila, and a worst-case O(n^2) closure on dense digraphs would solve Boolean matrix multiplication in O(n^2). Confirmed-audit, worded as 'not supported by the cited sources' because the primary texts were not accessed.",
       "- **E19**: the missing tildes, the missing qualifiers (amortized, randomized) and the Roditty initialization bound are confirmed from the abstracts above. Confirmed-audit.",
       "- No erratum for REL-7 (the hyperloop attribution is only partially verified), REL-18 and REL-19 (unverifiable here); they stay audited claims with those verdicts.", ""]
(ROOT / "audit/CITATION_AUDIT.md").write_text("\n".join(md), encoding="utf-8")
