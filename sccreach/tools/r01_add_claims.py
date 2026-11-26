"""R01 one-off: add claims found by the sentence sweep (IDs continue the prefixes)."""
import json, re, sys
sys.path.insert(0, "tools")
import quotes

P = "claims.json"
d = json.loads(open(P, encoding="utf-8").read())
have = {c["id"] for c in d["claims"]}

I = "rationale: "
NEW = [
 # id, section, class, quote, target, rounds, errata
 ("INT-14", "1", "DEF", "we say the current number of vertices and edges after any update are |V|=n and |E|=m respectively",
  "Digraph.n, Digraph.m (cost-model size parameters)", ["R12", "R32"], []),
 ("INT-15", "1", "COST", "Our focus is on deterministic algorithms that provide exact reachability information and constant-time O(1) queries",
  "queryReach_cost_const (with the corrected union-find, E07)", ["R33"], ["E07"]),
 ("INT-16", "1", "INFORMAL", "in the usual contexts where SCCs are computed, these graphs are often control-flow graphs (CFGs) and tend to be sparse",
  I + "empirical characterization of CFGs", ["R43"], []),
 ("INT-17", "1", "INFORMAL", "The algorithm uses union-find structures to efficiently merge SCCs during edge insertions and recomputes components locally during deletions using Nuutila's algorithm",
  I + "summary of the algorithms; covered by A1-*/A2-*", ["R43"], []),
 ("REL-17", "2", "CITED", "This algorithm uses two interleaved traversals of the graph to identify components as well as a representative node considered to be its entry",
  "audit/CITATION_AUDIT.md", ["R07"], []),
 ("REL-18", "2", "CITED", "The first algorithm does not store component root nodes, while the second one stores only possible root nodes for non-trivial components ... it leads to a simple extension to yield transitive closure information",
  "audit/CITATION_AUDIT.md", ["R07"], []),
 ("REL-19", "2", "CITED", "The primary difference is that Purdom's algorithm computes the SCCs in advance and did not make use of a stack thus requiring an extra topological sort",
  "audit/CITATION_AUDIT.md", ["R07"], []),
 ("REL-20", "2", "CITED", "This was improving on the previous best known decremental time of O(m sqrt{n})",
  "audit/CITATION_AUDIT.md", ["R07"], []),
 ("REL-21", "2", "CITED", "However, edge addition still requires a BFS recomputation starting from the target vertex ... ES-trees will not be used in this fully dynamic context as no known efficient computation can be done incrementally",
  "audit/CITATION_AUDIT.md", ["R07"], []),
 ("REL-22", "2", "INFORMAL", "an ideal algorithm could likely look at the exact changes that occurred to the DFS-tree to recompute SCCs very efficiently",
  I + "speculation about an alternative design", ["R43"], []),
 ("REL-23", "2", "INFORMAL", "Thus the fact that SCCs can significantly reduce the amount of storage needed to make reachability queries makes their combination in dynamic algorithms appropriate",
  I + "motivation; the precise storage statement is COR-20", ["R43"], []),
 ("ALG-21", "3", "PROVE", "This operation, referred to as unmerge, will require as input a complete disjoint set, and will effectively divide them back into individual set elements",
  "unmerge_complete_class (precondition) and unmerge_singletons", ["R31"], ["E07"]),
 ("ALG-22", "3", "INFORMAL", "Obviously, this improves the time complexity of the incremental case at the expense of the decremental one",
  I + "design judgement", ["R43"], []),
 ("ALG-23", "3", "PROVE", "Successor reachability information is maintained only as this is sufficient for any query regarding any edge in a digraph",
  "reach_query_complete (every pair query is decided by reach)", ["R14"], ["E09"]),
 ("ALG-24", "3", "PROVE", "before removal, reachability must be constructed for all nodes which reach the target node to make sure there is not another pathway to the source node",
  "deleteReach_recompute_sound (R17); subtractive propagation in R28", ["R17", "R28"], []),
 ("COR-30", "4", "COST", "Nuutila's algorithm with a single SCC has the same complexity but it cannot terminate early",
  "intactCheck_cost_le vs nuutila cost (R32 model)", ["R36"], []),
 ("COR-31", "4", "INFORMAL", "In fact, as far as the SCCs are concerned, the incremental algorithm is reasonably efficient, as we perform only a single propagation",
  I + "performance judgement; the exact bound is COR-9", ["R43"], []),
 ("COR-32", "4", "INFORMAL", "The classical algorithms and the proposed algorithm are generally intended for sparse graphs",
  I + "usage statement", ["R43"], []),
 ("EXP-7", "5", "EMPIRICAL", "The results exactly confirm the suspicion that if the graphs have a lot of non-trivial components or large components as in the first experiment, the incremental algorithm will perform exceptionally well ... the quadratic propagation of reachability information becomes the predominant factor",
  "audit/EMPIRICAL_AUDIT.md", ["R08"], []),
 ("EXP-8", "5", "EMPIRICAL", "IDA provides IDC scripting and can export function flow graphs in textual Graph Description Language (GDL) format ... the public repository redistributes only sanitized graph topology and labels sufficient to rerun the benchmark",
  "audit/EMPIRICAL_AUDIT.md (rerun instructions and sanitized corpus)", ["R08"], []),
 ("CON-2", "6", "INFORMAL", "although worst-case bounds are known for such an algorithm, there is more to be done to make this practical for very large graphs",
  I + "outlook", ["R43"], []),
 ("CON-3", "6", "INFORMAL", "both strong connectivity and reachability are used to lower the complexity and assist with computing the other",
  I + "claim of mutual assistance; the precise statements are ALG-8 and ALG-12", ["R43"], []),
 ("APB-14", "Appendix B", "INFORMAL", "multiple edges which all come from a single source node or go to a single target node ... However, we consider only arbitrary edges",
  I + "scope remark", ["R43"], []),
 ("APB-15", "Appendix B", "INFORMAL", "there are cases where the proposed batching algorithms would perform slower than the non-batching algorithms, unless the batch sizes are large",
  I + "performance judgement", ["R43"], []),
 ("APB-16", "Appendix B", "INFORMAL", "the algorithm as written is very easily adapted to the batching setting",
  I + "ease-of-adaptation judgement; the precise statements are APB-8 and APB-9", ["R43"], []),
 ("APC-7", "Appendix C", "INFORMAL", "large loops can and do occur in real programs ... So instead we opt for testing with both methods",
  I + "experimental design remark", ["R43"], []),
]

pages = open("source/published/88_106.layout.txt", encoding="utf-8").read().split("\f")


def pnorm(s):
    s = re.sub(r"-\n\s*", "", s)
    return re.sub(r"[^A-Za-z0-9]+", "", s).lower()


PN = [pnorm(p) for p in pages]
tex = quotes.norm(open("source/journal_tex/icaiincreachsccfullpaperfinal.tex", encoding="utf-8").read())

for cid, sec, cls, quote, target, rounds, errata in NEW:
    assert cid not in have, cid
    assert not quotes.missing_fragments(quote, tex), (cid, "quote not in TeX")
    hits = None
    for frag in quotes.parts(quote):
        n = quotes.norm(frag)
        h = [88 + i for i, p in enumerate(PN) if n in p]
        if h:
            hits = h
            break
    if not hits or len(hits) != 1:
        print("PAGE?", cid, hits)
    d["claims"].append({"id": cid, "section": sec, "page": hits[0] if hits else None, "quote": quote,
                        "class": cls, "target": target, "rounds": rounds, "errata": errata, "status": "open"})
open(P, "w", encoding="utf-8", newline="\n").write(json.dumps(d, indent=2, ensure_ascii=False) + "\n")
print("added", len(NEW), "total", len(d["claims"]))
