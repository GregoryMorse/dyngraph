"""Standalone OEIS program for the labeled reducible-flow-graph family.

The program is deliberately self-contained (Python standard library only)
and has no mutable module-level state.  ``reducible_labeled_system(nmax)``
computes six sequences simultaneously for 1 <= n <= nmax:

``labeled_reducible_cfgs``
    Reducible digraphs with distinguished entry 1 reaching every vertex.
``labeled_reducible_single_source``
    The same with entry 1 constrained to have in-degree zero.
``labeled_reducible_strong``
    Strongly connected digraphs reducible from vertex 1 (region weights).
``labeled_reducible_elections``
    Pairs (D, h), with one valid reducibility header elected in each source
    strongly connected component of D.
``labeled_reducible_cfgs_single_sink``
    Reducible entry-pointed digraphs with distinguished exit n reached from
    every vertex.
``labeled_reducible_ss_single_sink``
    Reducible digraphs with global source 1 and global sink n.

The recurrence is the labeled SCC-region decomposition from the companion
paper.  It uses integer arithmetic throughout.
"""

from math import comb


SEQUENCE_NAMES = (
    "labeled_reducible_cfgs",
    "labeled_reducible_single_source",
    "labeled_reducible_strong",
    "labeled_reducible_elections",
    "labeled_reducible_cfgs_single_sink",
    "labeled_reducible_ss_single_sink",
)


def reducible_labeled_system(nmax):
    """Return the six sequences as tuples, each indexed by n - 1."""
    if nmax < 1:
        return ((),) * len(SEQUENCE_NAMES)

    # c[m] is the number of possible contents of a block of size m:
    # one trivial block for m=1, otherwise a choice of header and region.
    c = {1: 1}
    B = {(0, 0): 1}  # block assemblies without cross edges
    D = {(0, 0): 1}  # acyclic header-entering cross assemblies
    W = {1: 1}       # strongly connected rooted reducible regions
    A = {}            # root-reachable assemblies
    Am = {(0, 0, 0): 1}  # sink-marked root-reachable assemblies

    def extend_tables(v):
        for k in range(1, v + 1):
            B[v, k] = sum(
                comb(v - 1, m - 1) * c[m] * B.get((v - m, k - 1), 0)
                for m in range(1, v - k + 2)
            )
            total = 0
            for kp in range(1, k + 1):
                sign = 1 if kp % 2 else -1
                for vp in range(kp, v + 1):
                    selected = B.get((vp, kp), 0)
                    rest = D.get((v - vp, k - kp), 0)
                    if selected and rest:
                        total += (
                            sign
                            * comb(v, vp)
                            * selected
                            * (1 << (vp * (k - kp)))
                            * rest
                        )
            D[v, k] = total

    def marked_product(vu, ku, vm, km):
        unmarked = D.get((vu, ku), 0)
        marked = B.get((vm, km), 0)
        if not unmarked or not marked:
            return 0
        sign = 1 if km % 2 == 0 else -1
        return sign * unmarked * marked * (1 << (vu * km))

    def marked_product_sum(vu, vm, blocks):
        return sum(
            marked_product(vu, ku, vm, blocks - ku)
            for ku in range(blocks + 1)
        )

    def build_reachable(vu, capacity):
        for blocks in range(vu + 1):
            if vu == 0:
                A[0, blocks, capacity] = 1 if blocks == 0 else 0
                continue
            if blocks == 0:
                A[vu, 0, capacity] = 0
                continue
            total = D.get((vu, blocks), 0) * (1 << (capacity * blocks))
            subtract = 0
            for kept_blocks in range(blocks):
                for kept_vertices in range(vu + 1):
                    kept = A.get(
                        (kept_vertices, kept_blocks, capacity), 0
                    )
                    rest = D.get(
                        (vu - kept_vertices, blocks - kept_blocks), 0
                    )
                    if kept and rest:
                        subtract += (
                            comb(vu, kept_vertices)
                            * kept
                            * rest
                            * (1 << ((vu - kept_vertices) * kept_blocks))
                        )
            A[vu, blocks, capacity] = total - subtract

    def build_sink_marked(vu, vm):
        for blocks in range(vu + vm + 1):
            if vu == 0 and vm == 0:
                continue
            if blocks == 0:
                Am[vu, vm, 0] = 0
                continue
            total = marked_product_sum(vu, vm, blocks) * (1 << blocks)
            subtract = 0
            for kept_blocks in range(blocks):
                for kept_unmarked in range(vu + 1):
                    for kept_marked in range(vm + 1):
                        kept = Am.get(
                            (kept_unmarked, kept_marked, kept_blocks), 0
                        )
                        rest = marked_product_sum(
                            vu - kept_unmarked,
                            vm - kept_marked,
                            blocks - kept_blocks,
                        )
                        if kept and rest:
                            subtract += (
                                comb(vu, kept_unmarked)
                                * comb(vm, kept_marked)
                                * kept
                                * rest
                                * (
                                    1
                                    << (
                                        (vu - kept_unmarked)
                                        * kept_blocks
                                    )
                                )
                            )
            Am[vu, vm, blocks] = total - subtract

    for v in range(1, nmax + 1):
        if v >= 2:
            other = v - 1
            for marked_vertices in range(other + 1):
                build_sink_marked(
                    other - marked_vertices, marked_vertices
                )
            W[v] = sum(
                comb(other, marked_vertices)
                * (1 << (other - marked_vertices))
                * sum(
                    Am.get(
                        (
                            other - marked_vertices,
                            marked_vertices,
                            blocks,
                        ),
                        0,
                    )
                    for blocks in range(other + 1)
                )
                for marked_vertices in range(other + 1)
            )
        c[v] = 1 if v == 1 else v * W[v]
        extend_tables(v)

    R, S, T = [], [], []
    for n in range(1, nmax + 1):
        for capacity in range(1, n + 1):
            build_reachable(n - capacity, capacity)
        S.append(
            1
            if n == 1
            else sum(A.get((n - 1, blocks, 1), 0) for blocks in range(n))
        )
        R.append(
            sum(
                comb(n - 1, capacity - 1)
                * W[capacity]
                * sum(
                    A.get((n - capacity, blocks, capacity), 0)
                    for blocks in range(n - capacity + 1)
                )
                for capacity in range(1, n + 1)
            )
        )
        T.append(sum(D.get((n, blocks), 0) for blocks in range(1, n + 1)))

    # Add a distinguished global sink.  G2 is for a separate sink vertex;
    # G3 is for an exit lying in one of the ordinary SCC regions.
    G2 = {0: {0: 1}}
    for v in range(1, nmax - 1):
        out = {}
        for blocks in range(1, v + 1):
            reachable = A.get((v, blocks, 1), 0)
            if reachable:
                out[blocks] = reachable << v
        for co_vertices in range(v):
            choose = comb(v, co_vertices)
            for co_blocks, co_count in G2[co_vertices].items():
                if not co_count:
                    continue
                for rest_blocks in range(1, v - co_vertices + 1):
                    rest = A.get(
                        (
                            v - co_vertices,
                            rest_blocks,
                            1 + co_vertices,
                        ),
                        0,
                    )
                    if rest:
                        key = co_blocks + rest_blocks
                        out[key] = (
                            out.get(key, 0)
                            - choose * co_count * rest
                        )
        G2[v] = out
    S2 = [1] if nmax == 1 else [1, 1] + [
        2 * sum(G2[n - 2].values()) for n in range(3, nmax + 1)
    ]

    G3 = {}
    for capacity in range(1, nmax):
        G3[0, capacity] = {}
        for v in range(1, nmax - capacity + 1):
            out = {}
            for blocks in range(1, v + 1):
                reachable = A.get((v, blocks, capacity), 0)
                if reachable:
                    out[blocks] = reachable
            for co_vertices in range(1, v):
                choose = comb(v - 1, co_vertices - 1)
                for co_blocks, co_count in G3[
                    co_vertices, capacity
                ].items():
                    if not co_count:
                        continue
                    for rest_blocks in range(
                        1, v - co_vertices + 1
                    ):
                        rest = A.get(
                            (
                                v - co_vertices,
                                rest_blocks,
                                capacity + co_vertices,
                            ),
                            0,
                        )
                        if rest:
                            key = co_blocks + rest_blocks
                            out[key] = (
                                out.get(key, 0)
                                - choose * co_count * rest
                            )
            G3[v, capacity] = out

    R2 = [1] + [
        W[n]
        + sum(
            comb(n - 2, capacity - 1)
            * W[capacity]
            * sum(G3[n - capacity, capacity].values())
            for capacity in range(1, n)
        )
        for n in range(2, nmax + 1)
    ]

    return tuple(
        tuple(sequence)
        for sequence in (
            R,
            S,
            [W[n] for n in range(1, nmax + 1)],
            T,
            R2,
            S2,
        )
    )


def sequence_terms(nmax):
    """Return a name -> terms dictionary for convenient OEIS use."""
    return dict(zip(SEQUENCE_NAMES, reducible_labeled_system(nmax)))


def count_labeled_reducible_strong(n):
    """Return the rooted strongly connected region count at size n."""
    if n == 0:
        return 1
    return reducible_labeled_system(n)[2][n - 1]


# Compatibility name used by the extracted higher-level OEIS family programs.
_reducible_labeled_system = reducible_labeled_system
