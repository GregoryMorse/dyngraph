"""R01 one-off: replace paraphrased quotes by fragments that occur in the journal TeX.
Claim IDs, classes and rounds are untouched."""
import json

P = "claims.json"
raw = open(P, encoding="utf-8").read()
d = json.loads(raw)

NEW = {
    "INT-4": ("A non-trivial SCC is one where ... |S|>1 or a single node x which has a self-loop ... "
              "(x,x) notin E ... nexists y in V"),
    "INT-5": ("If every SCC is collapsed into a single representative node with only its inter-SCC "
              "edges remaining, then the resulting graph is a directed acyclic graph (DAG)"),
    "INT-13": "SCCs have also been used as abstraction units in logical encodings",
    "REL-12": ("starting with every node in the graph which gives a time complexity of O(n^2+nm) "
               "reducing it to quadratic"),
    "REL-14": ("King ... O(n^2 log n) ... Demetrescu and Italiano ... O(n^2) ... "
               "initialization time of O(n^3) ... Sankowski ... worst-case ... Roditty ... "
               "initialization time to O(n^2)"),
    "ALG-11": ("but if it has not, the reachability information does not help break it into its "
               "smaller components"),
    "ALG-19": ("pred[v] = {x | (x,y) in E, y=v} ... succ[v] = {y | (x,y) in E, x=v} ... "
               "subGraph(S) = (S, {(x, y) | (x, y) in E, x in S y in S})"),
    "A1-1": "if x = y ... if x in scc ... reach[x] <- reach[x] cup {y} ... return",
    "A1-2": "xc <- lp.find(x); yc <- lp.find(y) ... if xc = yc return no SCC change",
    "A1-3": ("if xc in reach[yc] new SCC discovered ... lp.union(xc, v); scc.delete(v); "
             "reach.delete(v)"),
    "A1-5": "z notin scc[v] ... z notin V",
    "A1-6": "while P != {} ... remove some v from P",
    "A2-1": ("if x = y ... if x in scc ... {x} = scc[x] ... "
             "reach[x] <- reach[x] \\ {y} ... return"),
    "A2-2": ("S <- scc[xc] ... (subscc, subreach) <- nuutilaReachSCC(subGraph(S)) ... "
             "if |subscc| = 1 return"),
    "A2-4": ("Q <- {x | x in subscc}; P <- {} ... else ... "
             "P <- {xc}; R <- reach[yc] cup {yc}"),
    "A2-5": "reach[v] <- reach[v] \\ (R \\ ... c != v (reach[c] cup {c})",
    "COR-4": ("The propagation order being correct is proven by the fact that the DFS provides a "
              "topological ordering for a DAG"),
    "COR-25": "A-bigcup S in B (S) ... A-bigcup S in B (A cap S)",
    "CON-1": ("fully dynamic algorithms which can compute loop nesting forests for reducible and "
              "irreducible graphs are a logical extension to SCC maintenance"),
    "IMP-2": "remove some v from P ... any of",
    "IMP-3": "The public Git repository contains the Python 3 implementation",
}
PAGES = {"IMP-2": 94}

by = {c["id"]: c for c in d["claims"]}
for k, q in NEW.items():
    by[k]["quote"] = q
for k, p in PAGES.items():
    by[k]["page"] = p
by["CON-1"]["section"] = "6"
open(P, "w", encoding="utf-8", newline="\n").write(json.dumps(d, indent=2, ensure_ascii=False) + "\n")
