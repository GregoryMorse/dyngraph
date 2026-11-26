"""Negative tests for the checkers: seeded corruptions of a known-good
maintained state, each of which the corresponding checker MUST reject.
This makes the manuscript's claim that the invariant checkers are
"negative-tested by seeded corruption" a runnable, packaged fact.

Every case deep-copies the same verified base state (the four-vertex
noncanonicity witness, which carries nonempty re-entry records), applies
one corruption, and asserts that check_lnf_invariants raises (structural
I2a/I3/I4) or that the offline-oracle comparison detects the divergence
(I1/I3 exactness). A corruption that goes undetected is a driver FAILURE.
"""
import copy, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lnf"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

import dfs
from lnf_common import NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF, init_lnf, add_node_lnf
from lnf_irred import inc_havlak_lnf
from lnf_verify import (init_dfs_with_root, init_with_root_lnf,
                        check_lnf_invariants, adapt_offline_havlak)
from lnf_offline import new_algo_loops


def build_base():
    #the noncanonicity witness: nested irreducible loops with records
    root = 1
    succ = {1: [2, 3], 2: [1, 3, 4], 3: [1, 2, 4], 4: [1, 2, 3]}
    d = init_dfs_with_root(root)
    l = init_with_root_lnf(root, init_lnf())
    loopcounts, loopheaders, looptypes, loopentries = l
    pred = {v: set() for v in succ}
    sedges = [(a, b) for a in sorted(succ) for b in succ[a]]
    for n in (2, 3, 4):
        dfs.add_node_dfs(*d, n)
        add_node_lnf(n, loopheaders, looptypes)
    s2 = {v: set() for v in succ}
    for a, b in sedges:
        s2[a].add(b); pred[b].add(a)
        dfs.do_inc_add_edge_dfs(s2, d[0], d[1], d[2], a, b)
        inc_havlak_lnf(a, b, s2, pred, d[0], d[1],
                       loopcounts, loopheaders, looptypes, loopentries)
    #sanity: base state passes the checker and matches the oracle
    check_lnf_invariants(d[1], loopcounts, loopheaders, looptypes, loopentries)
    base = adapt_offline_havlak(new_algo_loops(s2, d[1]))
    assert tuple(base[1:4]) == (loopheaders, looptypes, loopentries)
    assert loopentries, "base state must carry re-entry records"
    return s2, pred, d, (loopcounts, loopheaders, looptypes, loopentries)


def expect_structural(name, corrupt):
    succ, pred, d, l = build_base()
    lc, lh, lt, le = (copy.deepcopy(x) for x in l)
    corrupt(succ, d, lc, lh, lt, le)
    try:
        check_lnf_invariants(d[1], lc, lh, lt, le)
    except ValueError as e:
        print("PASS %-38s -> rejected: %s" % (name, str(e.args[0])[:60]))
        return
    raise SystemExit("FAIL %s: corruption NOT detected by check_lnf_invariants" % name)


def expect_oracle(name, corrupt):
    succ, pred, d, l = build_base()
    lc, lh, lt, le = (copy.deepcopy(x) for x in l)
    corrupt(succ, d, lc, lh, lt, le)
    base = adapt_offline_havlak(new_algo_loops(succ, d[1]))
    if tuple(base[1:4]) == (lh, lt, le):
        raise SystemExit("FAIL %s: corruption NOT detected by oracle comparison" % name)
    print("PASS %-38s -> oracle comparison diverges" % name)


def main():
    some_irr = lambda le: next(iter(le))            # an irreducible header

    expect_structural("I4: counts vs types",
        lambda s, d, lc, lh, lt, le: lc.__setitem__(1, lc[1] + 1))
    expect_structural("I4: records on non-IRREDUCIBLE header",
        lambda s, d, lc, lh, lt, le: (lt.__setitem__(some_irr(le), REDUCIBLE),
                                      lc.__setitem__(2, lc[2] - 1),
                                      lc.__setitem__(1, lc[1] + 1)))
    expect_structural("I4: IRREDUCIBLE without records",
        lambda s, d, lc, lh, lt, le: le.pop(some_irr(le)))
    expect_structural("I3: empty entry dict retained",
        lambda s, d, lc, lh, lt, le: le[some_irr(le)].clear())
    expect_structural("I3: empty entry pred set retained",
        lambda s, d, lc, lh, lt, le: next(iter(le[some_irr(le)].values())).clear())
    expect_structural("I3b: entry not a descendant",
        lambda s, d, lc, lh, lt, le: le[some_irr(le)].__setitem__(1, {2}))
    expect_structural("I3: internal entry predecessor",
        lambda s, d, lc, lh, lt, le: next(iter(le[some_irr(le)].values())).add(
            next(v for v in le[some_irr(le)] )))
    expect_structural("I2a: header not an ancestor",
        lambda s, d, lc, lh, lt, le: lh.__setitem__(
            next(v for v in lh if lh[v] not in (0, None)), 4))
    expect_oracle("I1: header reassigned (oracle catch)",
        lambda s, d, lc, lh, lt, le: lh.__setitem__(
            next(v for v in lh if lh[v] not in (0, None) and v != 4), 0))
    expect_oracle("I3 exactness: dropped record pred (oracle catch)",
        lambda s, d, lc, lh, lt, le: next(iter(le[some_irr(le)].values())).pop())
    print("negative checks: all corruptions detected")


if __name__ == "__main__":
    main()
