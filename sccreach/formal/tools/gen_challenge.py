"""Generate Challenge.lean, Solution.lean and comparator.json (R44).

python -I formal/tools/gen_challenge.py --write   regenerate the three files
python -I formal/tools/gen_challenge.py --check   fail unless Challenge.lean, Solution.lean, comparator.json are exactly what
                                                  --write would produce from the development sources

Scheme. The Challenge is one standalone core-only file: the *definitions* of the development, copied verbatim from the source
files listed in FILES (every top-level `theorem`/`lemma`, with its docstring, and every `/-! -/` comment is dropped; everything
else, including docstrings of definitions, `namespace`, `variable` and `open` lines, is kept), followed by the headline
statements ending in `sorry`. The Solution imports the development (`public import SccReach`) and proves the same statements
from it. Comparator compares statements; it did not reject a changed definition body in the R10 negative control, so the
textual identity of the Challenge definitions with the development sources (this `--check`) is part of the trusted surface.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "SccReach"
FILES = ["Basic/VSet", "Basic/Digraph", "Basic/Paths", "Basic/SCC", "Spec/State", "Spec/Offline", "Defs", "Proof/Dynamic", "Proof/UnionFind", "Proof/RankUF", "Proof/Ackermann", "Proof/AmortSums", "Proof/AmortUF", "Complexity/UfTime"]
KEEP = set()  # theorem names the definitions need (none so far)
# definitions of the proof (potential, levels) that no headline statement mentions: left out to stay within the size budget
DROP = {"Proof/Ackermann": {"level", "iter", "D", "fg"}, "Proof/AmortUF": {"phi", "Phi", "Gd", "tagOf"}}
DROP_HEAD = re.compile(r"\(c : CState n\)|^structure CState|^inductive Reachable|^structure Good \(u : RUF n\)")

# (name, plain-language docstring, statement without the proof, proof term for the Solution)
HEADLINES = [
    ("query_correct",
     "Section 3, the query `lp.find(y) in reach[lp.find(x)]` (page 92). In every valid state the query answers exactly\n"
     "whether there is a path of length at least one from `x` to `y` (see E09: the reachability is the transitive, not the\n"
     "reflexive, closure).",
     "theorem query_correct {n : Nat} {G : Digraph n} {st : State n} (h : Inv G st) (x y : Fin n) :\n"
     "    st.query x y ↔ G.Reaches x y",
     "Inv.query_correct h x y"),
    ("inv_exists",
     "Non-vacuity of the invariant: every digraph has a valid state (the canonical offline one), so the statements that start from\n"
     "a valid state are not about an empty set of states.",
     "theorem inv_exists {n : Nat} (G : Digraph n) : ∃ st : State n, Inv G st",
     "⟨offline G, offline_inv G⟩"),
    ("add_correct",
     "Algorithm 1 (edge insertion, page 91), both the printed variant and the corrected one (E04). Starting from a valid\n"
     "state of `G0`, every run of the algorithm on the insertion of `(x, y)` ends in a valid state of the new graph.",
     "theorem add_correct {n : Nat} {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost} (var : Variant)\n"
     "    (h : Inv G0 st) (hrun : AddRun var (G0.insertEdge x y) x y st st2 c) : Inv (G0.insertEdge x y) st2",
     "AddRun.correct var h hrun"),
    ("add_exists",
     "Algorithm 1 never gets stuck: from a valid state there is a run for every inserted edge, in both variants.",
     "theorem add_exists {n : Nat} {G0 : Digraph n} {st : State n} (var : Variant) (h : Inv G0 st) (x y : Fin n) :\n"
     "    ∃ st2 c, AddRun var (G0.insertEdge x y) x y st st2 c",
     "AddRun.exists var h x y"),
    ("remove_correct",
     "Algorithm 2 (edge deletion, page 95) as corrected in this development (E01 to E03): any good oracle for the SCCs of\n"
     "a subgraph (Nuutila's algorithm, E10). From a valid state of `G0` containing the edge `(x, y)`, every run on its\n"
     "deletion ends in a valid state of `G0` minus `(x, y)`.",
     "theorem remove_correct {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st st2 : State n}\n"
     "    {x y : Fin n} {c : Cost} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)\n"
     "    (h : RemoveRunFix G O x y st st2 c) : Inv G st2",
     "removeEdgeFix_correct hO hI hG hE h"),
    ("remove_exists",
     "The corrected Algorithm 2 never gets stuck: from a valid state there is a run for every deleted edge.",
     "theorem remove_exists {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st : State n}\n"
     "    {x y : Fin n} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) :\n"
     "    ∃ st2 c, RemoveRunFix G O x y st st2 c",
     "removeEdgeFix_exists hO hI hG hE"),
    ("simpleOracle_good",
     "E10: the specification of the SCC subroutine of Algorithm 2 is fulfilled by a simple oracle, so the theorems above hold\n"
     "unconditionally.",
     "theorem simpleOracle_good {n : Nat} : Oracle.Good (simpleOracle : Oracle n)",
     "_root_.SccReach.simpleOracle_good"),
    ("add_cost_le",
     "Section 4, insertion cost (page 96), in the cost model of `doc/COST_MODEL.md`: the corrected insertion costs at most\n"
     "`8 (m + n^2 + n)` unit operations (`m` the edges after the insertion), with at most `m + n + 3` find operations.",
     "theorem add_cost_le {n : Nat} {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost} (h : Inv G0 st)\n"
     "    (hrun : AddRun Variant.fixed (G0.insertEdge x y) x y st st2 c) :\n"
     "    c.total ≤ 8 * ((G0.insertEdge x y).edgeCount + n * n + n) ∧ c.finds ≤ (G0.insertEdge x y).edgeCount + n + 3",
     "Complexity.addEdgeFix_cost_le h hrun"),
    ("add_visits_le",
     "E04: the corrected insertion visits every component root at most once, so at most `n` visits.",
     "theorem add_visits_le {n : Nat} {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost}\n"
     "    (h : Inv G0 st) (hrun : AddRun Variant.fixed (G0.insertEdge x y) x y st st2 c) : c.visits ≤ n",
     "AddRun.fixed_visits_le h hrun"),
    ("literal_add_exponential",
     "E04: with the visited test as printed (comparing a vertex with a set of roots) the number of visits is exponential: for\n"
     "every `k` there is a valid state and an insertion on `4k + 2` vertices with `2^(k+1) - 1` visits, each costing a union.",
     "theorem literal_add_exponential (k : Nat) : ∃ (n : Nat) (G0 : Digraph n) (st : State n) (x y : Fin n)\n"
     "    (st2 : State n) (c : Cost), Inv G0 st ∧ AddRun Variant.literal (G0.insertEdge x y) x y st st2 c ∧\n"
     "    c.visits = 2 ^ (k + 1) - 1 ∧ c.visits ≤ c.union",
     "by\n"
     "  obtain ⟨st2, c, h1, h2, h3, h4⟩ := Complexity.Ladder.addEdgeLit_visits_exponential (k := k)\n"
     "  exact ⟨4 * k + 2, Complexity.Ladder.graph k, Complexity.Ladder.st0 k, Complexity.Ladder.xv k, Complexity.Ladder.yv k,\n"
     "    st2, c, h1, h2, h3, h4⟩"),
    ("remove_cost_le",
     "Section 4, deletion cost (page 96): the corrected deletion costs at most `16 (n m + n^2 + n)` unit operations, with at\n"
     "most `2n` visits (the paper's `O(m + n^2)` does not hold, see E05 below).",
     "theorem remove_cost_le {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st st2 : State n} {x y : Fin n}\n"
     "    {c : Cost} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)\n"
     "    (h : RemoveRunFix G O x y st st2 c) :\n"
     "    c.total ≤ 16 * (n * G.edgeCount + n * n + n) ∧ c.visits ≤ 2 * n",
     "Complexity.removeEdgeFix_cost_le hO hI hG hE h"),
    ("deletion_not_linear",
     "E05: the deletion bound `O(m + n^2)` of the abstract and Section 4 fails for Algorithm 2. For every constant `C` there is\n"
     "a graph with an edge whose deletion has a run for every good oracle, but every run costs more than `C (m + n^2)`.",
     "theorem deletion_not_linear (C : Nat) : ∃ (n : Nat) (G0 : Digraph n) (x y : Fin n), G0.Edge x y ∧\n"
     "    (∀ O : Oracle n, O.Good → ∃ st, Inv G0 st ∧ ∃ st2 c, RemoveRunFix (G0.deleteEdge x y) O x y st st2 c) ∧\n"
     "    (∀ (O : Oracle n) (st st2 : State n) (c : Cost), Inv G0 st →\n"
     "      RemoveRunFix (G0.deleteEdge x y) O x y st st2 c → C * ((G0.deleteEdge x y).edgeCount + n * n) < c.total)",
     "by\n"
     "  obtain ⟨k, _, hlt, hex, hlow⟩ := Complexity.Layered.deletion_not_linear C\n"
     "  refine ⟨3 * k + 2, Complexity.Layered.graph k, Complexity.Layered.xv k, Complexity.Layered.yv k,\n"
     "    Complexity.Layered.hE_edge k, hex, fun O st st2 c hI h => ?_⟩\n"
     "  exact Nat.lt_of_lt_of_le hlt (hlow O st st2 c hI h)"),
    ("literal_remove_stuck",
     "E01: Algorithm 2 as printed chooses an element of the empty set (line 13). When the deleted edge splits its component,\n"
     "the printed algorithm has no run at all.",
     "theorem literal_remove_stuck {n : Nat} {G : Digraph n} {O : Oracle n} {x y : Fin n} {st : State n}\n"
     "    (hxy : x ≠ y) (hs : st.find x = st.find y) (hcard : (subRes O G st x).roots.card ≠ 1)\n"
     "    (hne : ∃ v, v ∈ (subRes O G st x).roots) :\n"
     "    ¬ ∃ (st2 : State n) (c : Cost), RemoveRun RVariant.literal G O x y st st2 c",
     "removeEdgeLit_stuck_of_split hxy hs hcard hne"),
    ("remove_without_propagation_invalid",
     "E02: without the propagation step after the split (the `min` variant) the result is not a valid state as soon as an\n"
     "ancestor component reached something that is no longer reachable.",
     "theorem remove_without_propagation_invalid {n : Nat} {G : Digraph n} {O : Oracle n} {x y : Fin n}\n"
     "    {st st2 : State n} {c : Cost} (hrun : RemoveRun RVariant.min G O x y st st2 c) (hxy : x ≠ y)\n"
     "    (hs : st.find x = st.find y) (hcard : (subRes O G st x).roots.card ≠ 1) {p t : Fin n} (hp : p ∈ st.dom)\n"
     "    (hpx : p ≠ st.find x) (hpr : p ∉ (subRes O G st x).roots) (ht : t ∈ st.reach p) (hnt : ¬ G.Reaches p t) :\n"
     "    ¬ Inv G st2",
     "removeEdgeMin_not_inv hrun hxy hs hcard hp hpx hpr ht hnt"),
    ("remove_seed_new_invalid",
     "E03: seeding the propagation with the new sub-components (as the prose of Appendix A suggests) loses the reachability of\n"
     "the old component: the result is not a valid state.",
     "theorem remove_seed_new_invalid {n : Nat} {G : Digraph n} {O : Oracle n} {x y : Fin n} {st st2 : State n}\n"
     "    {c : Cost} (hrun : RemoveRun RVariant.seedNew G O x y st st2 c) (hxy : x ≠ y)\n"
     "    (hs : st.find x = st.find y) (hcard : (subRes O G st x).roots.card ≠ 1) {v : Fin n}\n"
     "    (hv : v ∈ (subRes O G st x).roots) (hvR : v ∈ st.reach (st.find x) ∪ {st.find x}) (hcyc : G.Reaches v v)\n"
     "    (hcl : ∀ w z, G.SameSCC w v → G.Edge w z → G.SameSCC z v) : ¬ Inv G st2",
     "removeEdgeSeedNew_not_inv hrun hxy hs hcard hv hvR hcyc hcl"),
    ("literal_remove_stuck_instance",
     "E01, the premises of the statement above are satisfiable: on a three-vertex graph with a good oracle and a valid state, the\n"
     "deletion of an edge splits its component and the algorithm as printed has no run.",
     "theorem literal_remove_stuck_instance : ∃ (n : Nat) (G0 G : Digraph n) (O : Oracle n) (x y : Fin n) (st : State n),\n"
     "    O.Good ∧ Inv G0 st ∧ G = G0.deleteEdge x y ∧ G0.Edge x y ∧ x ≠ y ∧\n"
     "    ¬ ∃ (st2 : State n) (c : Cost), RemoveRun RVariant.literal G O x y st st2 c",
     "RefuteEx.literal_remove_stuck_instance"),
    ("min_remove_invalid_instance",
     "E02, the premises of the statement above are satisfiable: on a three-vertex graph with a good oracle and a valid state, a run\n"
     "of the variant without propagation exists, and every run ends in a state that is not valid.",
     "theorem min_remove_invalid_instance : ∃ (n : Nat) (G0 G : Digraph n) (O : Oracle n) (x y : Fin n) (st : State n),\n"
     "    O.Good ∧ Inv G0 st ∧ G = G0.deleteEdge x y ∧ G0.Edge x y ∧\n"
     "    (∃ (st2 : State n) (c : Cost), RemoveRun RVariant.min G O x y st st2 c) ∧\n"
     "    ∀ (st2 : State n) (c : Cost), RemoveRun RVariant.min G O x y st st2 c → ¬ Inv G st2",
     "RefuteEx.min_remove_invalid_instance"),
    ("seedNew_remove_invalid_instance",
     "E03, the premises of the statement above are satisfiable: on a four-vertex graph with a good oracle and a valid state, the\n"
     "deletion splits the component and every run of the variant seeded with the new sub-components ends in an invalid state.\n"
     "(The existence of a run of this hypothetical variant is not claimed.)",
     "theorem seedNew_remove_invalid_instance : ∃ (n : Nat) (G0 G : Digraph n) (O : Oracle n) (x y : Fin n) (st : State n),\n"
     "    O.Good ∧ Inv G0 st ∧ G = G0.deleteEdge x y ∧ G0.Edge x y ∧ x ≠ y ∧ st.find x = st.find y ∧\n"
     "    (subRes O G st x).roots.card ≠ 1 ∧\n"
     "    ∀ (st2 : State n) (c : Cost), RemoveRun RVariant.seedNew G O x y st st2 c → ¬ Inv G st2",
     "RefuteEx.seedNew_remove_invalid_instance"),
    ("query_reflexive_reading_fails",
     "E09: the maintained reachability is the transitive closure. On a single vertex without edges the query `x -> x` is false,\n"
     "although `x ->* x` holds with paths of length zero.",
     "theorem query_reflexive_reading_fails :\n"
     "    ∃ (G : Digraph 1) (st : State 1), Inv G st ∧ ¬ st.query 0 0 ∧ G.ReachesRefl 0 0",
     "_root_.SccReach.query_reflexive_reading_fails"),
    ("not_literallyTrivial",
     "E08: the definition of a trivial SCC as printed (a component with one vertex and no path from it to itself) is\n"
     "unsatisfiable: no vertex is literally trivial.",
     "theorem not_literallyTrivial {n : Nat} (G : Digraph n) (x : Fin n) : ¬ G.LiterallyTrivial x",
     "Digraph.not_literallyTrivial G x"),
    ("dynamic_prefix_inv",
     "Sections 3 and 4 together (the headline theorem of the development). Run any sequence of insertions and deletions from the\n"
     "empty graph with either insertion variant and any good oracle: after every prefix of the sequence the state is valid\n"
     "for the graph built so far, so every query is correct there.",
     "theorem dynamic_prefix_inv {n : Nat} {var : Variant} {O : Oracle n} (hO : O.Good) {G2 : Digraph n} {st2 : State n}\n"
     "    {c : Cost} (pre post : List (Dynamic.Upd n))\n"
     "    (h : Dynamic.DynRun var O Digraph.empty (State.initial n) (pre ++ post) G2 st2 c) :\n"
     "    ∃ G1 st1, Inv G1 st1 ∧ G1 = pre.foldl (fun g u => u.apply g) Digraph.empty ∧\n"
     "      ∀ a b, st1.query a b ↔ G1.Reaches a b",
     "Dynamic.prefix_inv hO pre post h"),
    ("dynamic_run_exists",
     "Non-vacuity of the dynamic theorem: from the empty graph, for any good oracle and every sequence of insertions and\n"
     "deletions there is a run of the algorithm (never stuck).",
     "theorem dynamic_run_exists {n : Nat} {var : Variant} {O : Oracle n} (hO : O.Good) (us : List (Dynamic.Upd n)) :\n"
     "    ∃ G2 st2 c, Dynamic.DynRun var O Digraph.empty (State.initial n) us G2 st2 c",
     "by\n"
     "  obtain ⟨st2, c, h⟩ := Dynamic.run_exists (var := var) hO (initial_inv n) us\n"
     "  exact ⟨_, st2, c, h⟩"),
    ("unionfind_amortized",
     "COR-8 (Section 3, the inverse-Ackermann claim, as corrected in E07): for union by rank with path compression (`RUF`), any\n"
     "sequence of `k` finds and unions starting from the initial forest visits at most `(3 alpha n + 5) k` nodes, where `alpha` is\n"
     "the inverse of the Ackermann function `A_k(1)` (`Ack.alpha`). Resets of whole classes are counted separately.",
     "theorem unionfind_amortized {n : Nat} {u : UnionFind.RUF n} {c k r : Nat}\n"
     "    (hr : UnionFind.RUF.Run (UnionFind.RUF.init n) u c k r) : c ≤ (3 * Ack.alpha n + 5) * k",
     "UnionFind.RUF.Run.total_cost hr"),
    ("dynamic_uf_time",
     "Section 4 with the union-find cost made explicit: for the corrected algorithm run on `u` updates from the empty graph, all\n"
     "unit operations, plus the union-find nodes visited by the finds and unions of the run (with union by rank and path\n"
     "compression), are bounded by `u B + (3 alpha n + 5) u (B + n) + u n`, where `B n = 16 (n^3 + n^2 + n)`.",
     "theorem dynamic_uf_time {n : Nat} {O : Oracle n} (hO : O.Good) {G2 : Digraph n} {st2 : State n}\n"
     "    {us : List (Dynamic.Upd n)} {c : Cost}\n"
     "    (h : Dynamic.DynRun Variant.fixed O Digraph.empty (State.initial n) us G2 st2 c)\n"
     "    {w : UnionFind.RUF n} {visited r : Nat}\n"
     "    (hR : UnionFind.RUF.Run (UnionFind.RUF.init n) w visited (c.finds + c.ufu) r) :\n"
     "    c.total + visited + c.unm ≤\n"
     "      us.length * Complexity.updBound n + (3 * Ack.alpha n + 5) * (us.length * (Complexity.updBound n + n)) + us.length * n",
     "Complexity.dynamic_uf_time hO h hR"),
]

HEADER = """module

/-! Challenge for the Lean formalization of Morse and Kozsik, "Incremental maintenance of strongly connected components and
reachability", AMI 63 (2026) 88-106.

Plain-language account. A digraph on `n` vertices is a successor set per vertex (`Digraph`). The algorithm maintains a state
(`State`): a root map `find` (the union-find), and, for every root, the set of vertices of its strongly connected component
(`scc`) and the set of vertices reachable from it by a path of length at least one (`reach`). `Inv G st` says the state is
correct for the graph `G`. `AddRun` is Algorithm 1 (edge insertion) and `RemoveRun` is Algorithm 2 (edge deletion) as relations
between states, so the theorems below hold for every run; both exist in the printed (`literal`) form and in the corrected form
(`fixed`, `RemoveRunFix`). The cost of a run is counted in the model of `doc/COST_MODEL.md` (`Cost`). The SCC subroutine of
Algorithm 2 (Nuutila's algorithm) is an `Oracle` with a specification (`Oracle.Good`).

Fidelity gaps. The theorems about the corrected algorithms formalize the corrected statements: the printed Algorithm 2 is stuck
(E01), the printed visited test makes insertion exponential (E04), the deletion bound O(m + n^2) is false (E05), and the union
find is an abstract root map (its concrete refinement is proved in the development, not in this file). The released Python
implementation (E12, E13) is verified in the development by hand-transcribed machines (rounds X01-X09), not in this file. The definitions below are copied verbatim from the development sources by
`formal/tools/gen_challenge.py`; the statements end in `sorry` here and are proved in `Solution.lean`. -/

"""


def chunks(text):
    """Split a Lean file into top-level chunks (a chunk starts at a column-0 line after a blank line)."""
    lines = text.split("\n")
    out, cur = [], []
    prev_blank = True
    depth = 0
    for ln in lines:
        inside = depth > 0
        depth += ln.count("/-") - ln.count("-/")
        if inside:
            cur.append(ln)
            prev_blank = False
            continue
        if ln.strip() == "":
            cur.append(ln)
            prev_blank = True
            continue
        if ln[0] not in " \t" and prev_blank and cur and any(l.strip() for l in cur):
            out.append("\n".join(cur).rstrip("\n"))
            cur = []
        cur.append(ln)
        prev_blank = False
    if any(l.strip() for l in cur):
        out.append("\n".join(cur).rstrip("\n"))
    return out


THM = re.compile(r"^(@\[[^\]]*\]\s*)*(private\s+)?(theorem|lemma)\s+([^\s:({\[]+)")


def head_line(chunk):
    ls = chunk.split("\n")
    i = 0
    if ls[0].startswith("/--"):
        while "-/" not in ls[i]:
            i += 1
        i += 1
    return ls[i] if i < len(ls) else ""


def body_of(rel):
    text = (SRC / (rel + ".lean")).read_text(encoding="utf-8")
    kept = []
    for ch in chunks(text):
        first = ch.split("\n")[0]
        if first == "module" or first.startswith(("public import", "import ")) or first.startswith("/-!"):
            continue
        m = THM.match(head_line(ch))
        if m and m.group(4) not in KEEP:
            continue
        md = DEF.match(head_line(ch))
        if md and md.group(2) in DROP.get(rel, ()):
            continue
        if DROP_HEAD.search(head_line(ch)):
            continue
        kept.append(ch)
    return "\n\n".join(kept)


DEF = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?(?:private\s+)?(def|abbrev)\s+([^\s:({\[]+)")


def def_names(body):
    ns, names = [], []
    for ch in chunks(body):
        for ln in ch.split("\n"):
            m = re.match(r"namespace\s+(\S+)", ln)
            if m:
                ns.append(m.group(1))
                continue
            if re.match(r"end\s+\S+", ln) and ns:
                ns.pop()
                continue
        h = head_line(ch)
        m = DEF.match(h)
        if m:
            nm = m.group(2)
            if nm.startswith("_root_."):
                names.append(nm[len("_root_."):])
            else:
                names.append(".".join(ns + [nm]))
    return names


def challenge_defs():
    parts, names = [], []
    for rel in FILES:
        b = body_of(rel)
        parts.append(b)
        # the namespace stack is per file: every file opens and closes `namespace SccReach`
        names += def_names(b)
    # consecutive files with the same header (`namespace SccReach`, `public section`, `open Classical`) share one section
    head = "namespace SccReach\n\npublic section\n\nopen Classical\n\n"
    tail = "\n\nend\n\nend SccReach"
    merged = [parts[0]]
    for b in parts[1:]:
        if b.startswith(head) and merged[-1].endswith(tail):
            merged[-1] = merged[-1][: -len(tail)] + chr(10) * 2 + b[len(head) - len("open Classical" + chr(10) * 2):]
        else:
            merged.append(b)
    return "\n\n".join(merged), names


def doc_comment(s):
    return "/-- " + s + " -/\n"


def statements(sorry):
    out = ["namespace SccReach", "", "public section", "", "namespace Headline", ""]
    for name, doc, stmt, proof in HEADLINES:
        out.append(doc_comment(doc) + stmt.replace("theorem " + name, "theorem " + name, 1) + " := " +
                   ("by\n  sorry" if sorry else (proof if proof.startswith("by\n") else proof)))
        out.append("")
    out += ["end Headline", "", "end", "", "end SccReach", ""]
    return "\n".join(out)


def build():
    defs, names = challenge_defs()
    challenge = HEADER + defs + "\n\n" + statements(True)
    solution = "module\n\npublic import SccReach\n\n" + statements(False)
    cfg = {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": ["SccReach.Headline." + h[0] for h in HEADLINES],
        "definition_names": sorted(set(names)),
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return challenge, solution, json.dumps(cfg, indent=2) + "\n"


def main():
    ch, so, cj = build()
    targets = {"Challenge.lean": ch, "Solution.lean": so, "comparator.json": cj}
    if "--write" in sys.argv:
        for f, t in targets.items():
            (ROOT / f).write_text(t, encoding="utf-8", newline="\n")
        print("wrote", ", ".join(targets), "Challenge lines:", ch.count("\n"), "bytes:", len(ch.encode()))
        return 0
    if "--check" in sys.argv:
        bad = [f for f, t in targets.items() if (ROOT / f).read_text(encoding="utf-8") != t]
        for f in bad:
            print("FAIL differs from the generated text:", f)
        n = ch.count("\n")
        if n > 1000 or len(ch.encode()) > 100 * 1024:
            print("FAIL Challenge over budget", n, len(ch.encode()))
            bad.append("budget")
        return 1 if bad else 0
    print(__doc__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
