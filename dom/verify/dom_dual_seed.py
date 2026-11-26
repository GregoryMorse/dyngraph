"""Native causal context seeds for the marked-failure research route.

The producer uses the deleted token and OLD D/B/R only. It performs no
post-update graph solve, no pair enumeration, and no failure-tree copy.
It does NOT produce the changed skeletons or maintain a dual-fault oracle.
Certificate-loss rebuilds are disclosed research work. Checker LT solves
run after the native descriptor is fixed and never supply a producer field.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_divergent_support import DivergentSupport, ancestor, intervals


@dataclass(frozen=True)
class Descriptor:
    kind: str
    head: int
    version: int


@dataclass
class Catalog:
    descriptor: Descriptor
    contexts: set
    location: dict
    banks: dict
    represented_pairs: int

    def permits_pair(self, failed, newly_dominating):
        """Called by the checker only; no product is enumerated by build."""
        a = self.location.get(failed)
        b = self.location.get(newly_dominating)
        return a is not None and b is not None and a[0] == b[0] and a[1] != b[1]


class DualSeedView:
    def __init__(self, support, version, work):
        self.support, self.version, self.work = support, version, work
        self.pending, self.last_token, self.materialized = None, None, False

    def _issue(self, kind, head, token):
        self.pending = Descriptor(kind, head, self.version)
        self.last_token, self.materialized = token, False
        self.work["native_descriptors_produced"] += 1
        return self.pending

    def before_delete(self, token):
        c = self.support
        if not isinstance(token, int) or not 0 <= token < len(c.active):
            raise ValueError("invalid original input token")
        if not c.exact or not c.active[token]:
            raise RuntimeError("old certificate required")
        if self.last_token is not None and c.active[self.last_token]:
            raise RuntimeError("consume the issued original deletion before another seed")
        u, v = c.arcs[token]
        self.work["native_deleted_token_tests"] += 1
        first = c.pair_first[(u, v)]
        parallel = first if first != token else c.next[token]
        if u not in c.d or v == c.root or u == v or parallel is not None:
            return self._issue("EMPTY", v, token)
        if token in c.certificate:
            return self._issue("OUTSIDE_OLD_D_PATH", v, token)
        return self._issue("DUAL_EXCLUSIVE_PRODUCT", v, token)

    def walk(self, tree, head):
        result = []
        while head is not None:
            result.append(head)
            self.work["native_parent_steps"] += 1
            head = tree[head]
        result.reverse()
        return result

    def materialize(self, descriptor):
        """O(n) seed work; the two side lists stay opaque, not n^2 points."""
        if descriptor.version != self.version or descriptor is not self.pending or self.materialized:
            raise RuntimeError("unissued, stale or already materialized old-tree descriptor")
        self.materialized = True
        c = self.support
        contexts, location, banks = set(), {}, {}
        if descriptor.kind == "EMPTY":
            return Catalog(descriptor, contexts, location, banks, 0)
        if descriptor.kind == "OUTSIDE_OLD_D_PATH":
            for b in c.names:
                self.work["native_context_inspections"] += 1
                if b != c.root and not ancestor(c.dbounds, b, descriptor.head):
                    contexts.add(b)
            self.work["native_contexts_exposed"] += len(contexts)
            return Catalog(descriptor, contexts, location, banks, 0)
        assert descriptor.kind == "DUAL_EXCLUSIVE_PRODUCT"
        self.work["native_dual_catalogs"] += 1
        blue = self.walk(c.b, descriptor.head)
        red = self.walk(c.rtree, descriptor.head)
        common = set(self.walk(c.d, descriptor.head))
        assert set(blue) & set(red) == common
        for side, path in enumerate((blue, red)):
            zone = None
            for v in path:
                self.work["native_context_inspections"] += 1
                if v in common:
                    zone = v
                else:
                    assert zone is not None and v not in location
                    location[v] = zone, side
                    banks.setdefault((zone, side), []).append(v)
        represented = 0
        for (zone, side), bank in banks.items():
            self.work["native_context_inspections"] += len(bank)
            opposite = banks.get((zone, 1-side))
            if opposite:
                contexts.update(bank)
                if side == 0:
                    represented += 2*len(bank)*len(opposite)
        self.work["native_contexts_exposed"] += len(contexts)
        self.work["implicit_candidate_pair_volume"] += represented
        self.work["peak_catalog_vertices"] = max(self.work["peak_catalog_vertices"], len(location))
        return Catalog(descriptor, contexts, location, banks, represented)


def failure_tree(arcs, active, vertices, root, failed, work, restore=None, all_active=False):
    from dominators import tarjan_doms
    work["checker_failure_LT_calls"] += 1
    graph = {v: [] for v in vertices if v != failed}
    for token, (u, v) in enumerate(arcs):
        work["checker_input_records_inspected"] += 1
        if (all_active or active[token] or token == restore) and u != failed and v != failed:
            graph[u].append(v)
    return dict(tarjan_doms(root, graph, use_ds=False).pred)


def check_transition(arcs, active, c, token, catalog, work):
    """Checks ALL failure trees, not just their original-tail compression."""
    _, struck = arcs[token]
    changed = set()
    for b in c.names:
        if b == c.root:
            continue
        old = failure_tree(arcs, active, c.names, c.root, b, work, restore=token)
        new = failure_tree(arcs, active, c.names, c.root, b, work)
        if old != new:
            changed.add(b)
            assert b in catalog.contexts, ("missed context", b, struck, catalog.descriptor)
        if catalog.descriptor.kind == "EMPTY":
            assert old == new
        ob, nb = intervals(old, c.root), intervals(new, c.root)
        if catalog.descriptor.kind == "DUAL_EXCLUSIVE_PRODUCT":
            assert old.keys() == new.keys(), "a preserved divergent pair preserves root-failure reachability"
        for y in new:
            q = y
            while q is not None:
                if not ancestor(ob, q, y):
                    work["checker_new_ancestor_facts"] += 1
                    assert struck in old and not ancestor(ob, q, struck)
                    assert struck not in new or ancestor(nb, q, struck), ("causal-head law", b, q, y, struck)
                    if catalog.descriptor.kind == "DUAL_EXCLUSIVE_PRODUCT":
                        assert catalog.permits_pair(b, q), ("opposite-zone law", b, q, y, struck)
                q = new[q]
    work["checker_changed_contexts"] += len(changed)
    work["checker_changed_"+catalog.descriptor.kind] += len(changed)
    work["checker_false_context_seeds"] += len(catalog.contexts-changed)


def audit_word(vertices, original_arcs, tokens, root=0, check_each=True):
    active, work = [True]*len(original_arcs), Counter()
    private = {v: i+1 for i, v in enumerate(vertices)}
    arcs = [(private[u], private[v]) for u, v in original_arcs]
    epoch = 0

    def birth():
        nonlocal epoch
        ids = [i for i, alive in enumerate(active) if alive]
        work["research_birth_input_slots_scanned"] += len(active)
        c = DivergentSupport(vertices, [original_arcs[i] for i in ids], root)
        epoch += 1
        work["research_certificate_births"] += 1
        work["research_birth_anchor_steps"] += c.anchor_steps
        work["research_birth_lowhigh_units"] += c.lowhigh_reference_units
        c.verify()
        work["checker_certificate_verifications"] += 1
        return c, DualSeedView(c, epoch, work), {i: local for local, i in enumerate(ids)}

    c, view, local_ids = birth()
    first_certificate_global = {g for g, local in local_ids.items() if local in c.certificate}
    if not check_each:
        assert set(tokens).isdisjoint(first_certificate_global)
    for token in tokens:
        assert active[token]
        descriptor = view.before_delete(local_ids[token])
        catalog = view.materialize(descriptor)  # Fixed before any graph checker.
        work["native_deletions"] += 1
        work["seed_"+descriptor.kind] += 1
        status = c.delete(local_ids[token])["status"]
        active[token] = False
        if check_each:
            check_transition(arcs, active, c, token, catalog, work)
        if status == "NEEDS_REPAIR":
            assert descriptor.kind == "OUTSIDE_OLD_D_PATH"
            work["unsupported_certificate_repairs"] += 1
            c, view, local_ids = birth()  # Explicit, unpriced research fallback.
        else:
            assert descriptor.kind != "OUTSIDE_OLD_D_PATH"
    if not check_each:
        # Equal endpoints pinch every intermediate graph under deletions.
        # Used only by the legal false-product family below.
        for b in c.names:
            if b != c.root:
                old = failure_tree(arcs, active, c.names, c.root, b, work, all_active=True)
                new = failure_tree(arcs, active, c.names, c.root, b, work)
                assert old == new
                work["checker_equal_endpoint_contexts"] += 1
    c.verify()
    work["checker_certificate_verifications"] += 1
    n, deletions = len(vertices), len(tokens)
    assert work["native_parent_steps"] <= 3*n*work["native_dual_catalogs"]
    assert work["native_context_inspections"] <= 3*n*deletions
    assert work["native_contexts_exposed"] <= n*deletions
    return dict(work, n=n, m=len(original_arcs), first_certificate_size=len(first_certificate_global),
                word_hits_first_certificate=sum(token in first_certificate_global for token in tokens),
                harness_native_static_dom_solves=work["research_certificate_births"],
                native_pair_enumerations=0, native_failure_solves=0,
                native_skeleton_updates_implemented=False,
                descriptor_scope="OLD tree version only; a causal candidate seed, not actual changed-record enumeration")


def flat_miss_fixture():
    vertices = ("r", "b", "c", "p", "q")
    arcs = [("r", "b"), ("r", "c"), ("b", "p"), ("b", "q"),
            ("c", "p"), ("c", "q"), ("p", "b"), ("q", "b"), ("r", "p")]
    c = DivergentSupport(vertices, arcs, "r")
    # Explicit valid old pair: this fixture checks the theorem for ANY
    # divergent pair, not only the static constructor's direct-root choice.
    root, b, z, p, q = (c.index[v] for v in vertices)
    c.b = {root: None, b: root, z: root, p: b, q: b}
    c.rtree = {root: None, b: root, z: root, p: z, q: z}
    c.btoken = {b: 0, z: 1, p: 2, q: 3}
    c.rtoken = {b: 0, z: 1, p: 4, q: 5}
    c.bbounds = intervals(c.b, root)
    c.certificate = set(c.btoken.values()) | set(c.rtoken.values())
    c.verify()
    work = Counter()
    view = DualSeedView(c, 1, work)
    for invalid in (-1, len(c.arcs), "8"):
        try:
            view.before_delete(invalid)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid original token accepted")
    descriptor = view.before_delete(8)
    try:
        view.before_delete(8)
    except RuntimeError:
        pass
    else:
        raise AssertionError("a seed must come from the next genuine deletion")
    try:
        view.materialize(Descriptor(descriptor.kind, descriptor.head, descriptor.version))
    except RuntimeError:
        pass
    else:
        raise AssertionError("forged same-version descriptor accepted")
    catalog = view.materialize(descriptor)
    try:
        view.materialize(descriptor)
    except RuntimeError:
        pass
    else:
        raise AssertionError("independent catalog replay accepted")
    assert catalog.contexts == {b, z} and catalog.represented_pairs == 2
    assert catalog.permits_pair(b, z) and catalog.permits_pair(z, b)
    assert c.delete(8)["status"] == "UNCHANGED"
    check_transition(c.arcs, c.active, c, 8, catalog, work)
    assert work["checker_changed_contexts"] == 2 and work["checker_new_ancestor_facts"] == 2
    c.verify()
    return dict(work, contexts=["b", "c"], supplied_old_pair=True,
                current_D_unchanged=True, native_pair_enumerations=0)


def false_product_family(length):
    """Three intact rails; every extra deletion has a quadratic false seed.

    Uses the REAL fixed static low-high constructor, not a supplied pair.
    Last-rail arcs precede extra arcs, so whichever two rails the constructor
    chooses, both stored paths have full length and all extras miss them.
    """
    h = length
    rails = [tuple(range(1+s*length, 1+(s+1)*length)) for s in range(3)]
    heads = tuple(range(3*length+1, 3*length+h+1))
    vertices = tuple(range(3*length+h+1))
    arcs = []
    for rail in rails:
        arcs.extend(zip((0,)+rail[:-1], rail))
    for v in heads:
        arcs.extend((rail[-1], v) for rail in rails)
    begin = len(arcs)
    for v in heads:
        for rail in rails:
            arcs.extend((u, v) for u in rail[:-1])
    tokens = tuple(range(begin, len(arcs)))
    row = audit_word(vertices, arcs, tokens, check_each=False)
    assert row["word_hits_first_certificate"] == 0
    assert row["research_certificate_births"] == 1
    assert row["seed_DUAL_EXCLUSIVE_PRODUCT"] == 3*h*(length-1)
    assert row["implicit_candidate_pair_volume"] == 6*h*length*length*(length-1)
    assert row["native_contexts_exposed"] == 6*h*length*(length-1)
    assert row.get("unsupported_certificate_repairs", 0) == 0
    assert row["checker_equal_endpoint_contexts"] == len(vertices)-1
    return dict(row, length=length, heads=h, all_failure_trees_unchanged_by_pinching=True,
                pair_volume_over_mn=row["implicit_candidate_pair_volume"]/(len(arcs)*len(vertices)))


def regression(random_words, exhaustive):
    rng, totals = random.Random(20261005), Counter()
    for _ in range(random_words):
        n = rng.randrange(3, 9)
        vertices = tuple(range(n))
        arcs = [(u, v) for u in vertices for v in vertices if u != v and rng.random() < .45]
        tokens = list(range(len(arcs)))
        rng.shuffle(tokens)
        row = audit_word(vertices, arcs, tokens)
        for key, value in row.items():
            if isinstance(value, int) and not isinstance(value, bool):
                if key == "peak_catalog_vertices":
                    totals[key] = max(totals[key], value)
                else:
                    totals[key] += value
    four = Counter()
    if exhaustive:
        vertices = tuple(range(4))
        universe = [(u, v) for u in vertices for v in vertices if u != v]
        for mask in range(1 << len(universe)):
            arcs = [e for i, e in enumerate(universe) if mask >> i & 1]
            for token in range(len(arcs)):
                row = audit_word(vertices, arcs, [token])
                for key, value in row.items():
                    if isinstance(value, int) and not isinstance(value, bool):
                        if key == "peak_catalog_vertices":
                            four[key] = max(four[key], value)
                        else:
                            four[key] += value
        assert four["native_deletions"] == 24576
    mixed = audit_word((0, "a", ("b",)), [(0, "a"), (0, "a"), ("a", ("b",)),
                       (("b",), "a"), (0, ("b",)), ("a", "a"), (("b",), 0)], tuple(range(7)))
    return dict(contract="Native O(n) causal seed only; full marked-skeleton repair OPEN",
                seed=20261005, random_words=random_words, random=dict(totals),
                exhaustive_four=dict(four), mixed_names_parallel_root_arc=mixed,
                flat_miss=flat_miss_fixture(), false_products=[false_product_family(t) for t in (4, 8, 16, 32, 64)],
                accounting="Production has no failure solve or pair expansion. LT/checker work and research certificate rebuilds are separate; neither is an amortized update implementation.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = regression(args.random_words, args.exhaustive_four)
    encoded = json.dumps(result, indent=2)
    if args.output:
        args.output.write_text(encoded+"\n", encoding="utf-8")
    print(encoded)


if __name__ == "__main__":
    main()
