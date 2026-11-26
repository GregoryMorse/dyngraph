"""Prototype refined focus-return table built directly in two-label messages.

Unlike open_degree_state_census.py, this never constructs the legacy
degree-multiset focus level.  Structural keys retain only the number of open
free vertices; all degree information sits in the finite colored message.
The production _ffd_asm table remains the independent assembly kernel.
"""

from collections import Counter
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
import marshal
import os
import sqlite3
import sys
import time
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core as c
from open_degree_packed import (
    ZERO, UNIT, asm_atom, mul, open_atom, settled_atom)

MISSING_ASM_KEYS = []
TRACED_ASM_KEYS = set()


def add_scaled(out, key, msg, scalar=1):
    if not scalar:
        return
    old = out.get(key, ZERO)
    out[key] = tuple(old[i] + scalar * msg[i] for i in range(7))


def cleaned(table):
    return {key: msg for key, msg in table.items() if any(msg)}


@lru_cache(1)
def _message_index_connection():
    explicit = os.environ.get("RFG_COLORED_ASM_INDEX")
    path = (Path(explicit) if explicit else
            Path(c.__file__).resolve().parent /
            "ffd_asm_message_tables.sqlite3")
    if not path.exists():
        if explicit:
            raise FileNotFoundError(path)
        return None
    conn = sqlite3.connect("file:%s?mode=ro" % path.resolve(), uri=True)
    fmt = conn.execute(
        "SELECT value FROM metadata WHERE name='format'").fetchone()
    weights = conn.execute(
        "SELECT value FROM metadata WHERE name='fiber_weights'").fetchone()
    if (fmt != ("zlib-compressed-marshal-colored2-v1",) or
            weights != ("W2=1,W3=15",)):
        conn.close()
        raise ValueError(("invalid colored assembly index", path))
    original_path = Path(c.__file__).resolve().parent / \
        "ffd_asm_tables.sqlite3"
    if original_path.exists():
        original = sqlite3.connect(
            "file:%s?mode=ro" % original_path.resolve(), uri=True)
        try:
            source_sha = original.execute(
                "SELECT value FROM metadata WHERE name='source_sha256'")\
                .fetchone()
        finally:
            original.close()
        actual_sha = conn.execute(
            "SELECT value FROM metadata WHERE name='source_sha256'")\
            .fetchone()
        if actual_sha != source_sha:
            conn.close()
            raise ValueError(("stale colored assembly index", path))
    return conn


@lru_cache(None)
def asm_projected(child_count, szr, emb, harr):
    """Project an indexed assembly table once, then release its full rows."""
    key = (child_count, szr, emb, harr)
    conn = _message_index_connection()
    if conn is not None:
        row = conn.execute(
            "SELECT payload FROM tables WHERE c=? AND ff=? AND embits=? "
            "AND rflag=?", key).fetchone()
        if row is not None:
            return marshal.loads(zlib.decompress(row[0]))
    MISSING_ASM_KEYS.append(key)
    if child_count == 0 and emb == 0 and harr == 0:
        from zero_cone_two_label import zero_cone_assembly
        return zero_cone_assembly(szr)
    if os.environ.get("RFG_FAIL_ON_MISSING_ASM"):
        raise KeyError(("assembly index miss", key))
    tab = c._ffd_asm(*key)
    out = {}
    for (dk, exm, rin, rdk, ms), weight in tab.items():
        opened = sum(rf for _deg, rf in ms)
        packed_key = (dk, exm, rin, rdk, opened)
        add_scaled(out, packed_key, asm_atom(ms), weight)
    del tab
    # Both keys can alias the same large dictionary.  The projected table is
    # now sufficient for this exact two-label focus recurrence.
    c._ff_state.pop(("dasm",) + key, None)
    c._ff_state.pop(("dasmdisk-one",) + key, None)
    return cleaned(out)


@lru_cache(None)
def asm_eligible_one_label(child_count, szr, emb, harr, required):
    """Sum eligible exit masks and filter shapes before the layer DP.

    A one-label consumer sees only mass and the two first degree moments.
    Its exit-mask test is ``exm & required == required``.  Binomially sum
    all masks satisfying that test; no degree multiset or per-mask table is
    ever constructed.  The result has the same key and message interface as
    ``asm_projected``, with higher-label components identically zero.
    """
    n = child_count
    if required >> n:
        raise ValueError((n, szr, emb, harr, required))
    embedded = c._bit_count(emb)
    portals = n - embedded
    needed_embedded = c._bit_count(required & emb)
    needed_portal = c._bit_count(required & ~emb)

    def choose(total, selected):
        return comb(total, selected) if 0 <= selected <= total else 0

    shapes = (c._ff_rooted_tree_shapes(n + 1) if n else (None,))
    out = {}
    for shape in shapes:
        if n:
            targets, profile = c._ff_shape_focus_data(shape)
            n00, n01, n10, n11 = profile
        else:
            targets, n00, n01, n10, n11 = (), 0, 0, 0, 0
        exits = n10 + n11
        eligible = 0
        for pin in range(needed_portal, portals + 1):
            pout = portals - pin
            eligible += (
                choose(portals - needed_portal,
                       pin - needed_portal)
                * choose(embedded - needed_embedded,
                         exits - pin - needed_embedded)
                * choose(exits - pin, n11 - pin)
                * choose(n - exits - pout, n01 - pout))
        if not eligible:
            continue
        if n:
            shape_factor, rem = divmod(
                factorial(n00) * factorial(n01)
                * factorial(n10) * factorial(n11),
                c._ff_shape_aut(shape))
            assert rem == 0
        else:
            shape_factor = 1
        fpred = [0] * n
        for i, target in enumerate(targets):
            if target >= 0:
                fpred[target] |= 1 << i
        for ((dk, rin, rdk), (_n0, n1)), stat in \
                c._ffdp_stat_tree(n, szr, harr, tuple(fpred)).items():
            key = (dk, required, rin, rdk, n1)
            mass, settled, opened = stat
            add_scaled(out, key,
                       (mass, settled, opened, 0, 0, 0, 0),
                       eligible * shape_factor)
    return cleaned(out)


@lru_cache(None)
def asm_eligible_two_label(child_count, szr, emb, harr, required):
    """Shape-filtered seven-moment assembly for a required exit mask.

    The structural eligibility sum is the same as in the one-label quotient.
    Each surviving shape uses the finite second-moment layer DP.  Neither
    positive-degree partitions nor the full exit-mask table are built.
    """
    n = child_count
    if required >> n:
        raise ValueError((n, szr, emb, harr, required))
    embedded = c._bit_count(emb)
    portals = n - embedded
    needed_embedded = c._bit_count(required & emb)
    needed_portal = c._bit_count(required & ~emb)

    def choose(total, selected):
        return comb(total, selected) if 0 <= selected <= total else 0

    shapes = (c._ff_rooted_tree_shapes(n + 1) if n else (None,))
    from focus_two_label_moment import tree as moment_tree
    out = {}
    for shape in shapes:
        if n:
            targets, profile = c._ff_shape_focus_data(shape)
            n00, n01, n10, n11 = profile
        else:
            targets, n00, n01, n10, n11 = (), 0, 0, 0, 0
        exits = n10 + n11
        eligible = 0
        for pin in range(needed_portal, portals + 1):
            pout = portals - pin
            eligible += (
                choose(portals - needed_portal, pin - needed_portal)
                * choose(embedded - needed_embedded,
                         exits - pin - needed_embedded)
                * choose(exits - pin, n11 - pin)
                * choose(n - exits - pout, n01 - pout))
        if not eligible:
            continue
        if n:
            shape_factor, rem = divmod(
                factorial(n00) * factorial(n01)
                * factorial(n10) * factorial(n11),
                c._ff_shape_aut(shape))
            assert rem == 0
        else:
            shape_factor = 1
        fpred = [0] * n
        for i, target in enumerate(targets):
            if target >= 0:
                fpred[target] |= 1 << i
        for ((dk, rin, rdk), (_settled, opened)), vec in \
                moment_tree(n, szr, harr, tuple(fpred)).items():
            key = (dk, required, rin, rdk, opened)
            add_scaled(out, key, vec, eligible * shape_factor)
    return cleaned(out)


@lru_cache(None)
def assembly_index_contains(child_count, szr, emb, harr):
    conn = _message_index_connection()
    if conn is None:
        return False
    return conn.execute(
        "SELECT 1 FROM tables WHERE c=? AND ff=? AND embits=? AND rflag=?",
        (child_count, szr, emb, harr)).fetchone() is not None


@lru_cache(None)
def mapped_slot(s, mtot, ctot, em, r_i, one_label=False):
    sub = level(s - 1, mtot - (em == "m"),
                ctot - (em == "c"), r_i, one_label)
    out = {}
    for (d_i, rd_i, tgs_i, qh_i, opened_i), msg in sub.items():
        for bit in ((1,) if d_i - rd_i == 0 else (0, 1)):
            t_i = d_i - rd_i + bit
            atom = UNIT
            if em == "c":
                key = (tgs_i + ((t_i, rd_i),), qh_i, opened_i)
            elif em == "m":
                key = (tgs_i, qh_i + rd_i, opened_i)
            elif rd_i:
                key = (tgs_i, qh_i, opened_i + 1)
                atom = open_atom(t_i)
            else:
                key = (tgs_i, qh_i, opened_i)
                atom = settled_atom(t_i)
            add_scaled(out, key, mul(msg, atom))
    return cleaned(out)


@lru_cache(None)
def level(k, mo, ch, har, one_label=False):
    res = {}
    if not (0 <= mo + ch + har <= k and min(mo, ch) >= 0):
        return res
    for child_count in range(k + 1):
        trace_level = (os.environ.get("RFG_TRACE_LEVEL_9201")
                       and (k, mo, ch, har) == (9, 2, 0, 1))
        level_started = time.perf_counter() if trace_level else 0
        if trace_level:
            print("LEVEL_BEGIN", child_count, flush=True)
        acc = {}

        def rec(i, szr, mor, chr_, fr, harr, emb, exreq,
                slots, descs, wacc):
            if i == child_count:
                if mor or chr_ or szr - harr != fr:
                    return
                mult = Counter(descs)
                permfac = factorial(child_count)
                for multiplicity in mult.values():
                    permfac //= factorial(multiplicity)
                slotprod = {((), 0, 0): UNIT}
                for slot in slots:
                    nxt = {}
                    for (tgs, qh, opened), msg in slotprod.items():
                        for (tga, qa, opena), smsg in slot.items():
                            key = (tuple(sorted(tgs + tga)),
                                   qh + qa, opened + opena)
                            add_scaled(nxt, key, mul(msg, smsg))
                    slotprod = cleaned(nxt)
                asm_started = time.perf_counter() if trace_level else 0
                if trace_level:
                    print("ASM_BEGIN", (child_count, szr, emb,
                                        harr, exreq), flush=True)
                if one_label:
                    ktab = asm_eligible_one_label(
                        child_count, szr, emb, harr, exreq)
                elif (not os.environ.get("RFG_FORCE_SHAPE_ELIGIBLE")
                      and (not os.environ.get("RFG_SHAPE_MIN_WIDTH")
                           or child_count + szr < int(
                               os.environ["RFG_SHAPE_MIN_WIDTH"]))
                      and (child_count == 0 or assembly_index_contains(
                          child_count, szr, emb, harr))):
                    ktab = asm_projected(child_count, szr, emb, harr)
                else:
                    trace_key = (child_count, szr, emb, harr, exreq)
                    if (os.environ.get("RFG_TRACE_MISSING_ASM") and
                            trace_key not in TRACED_ASM_KEYS):
                        TRACED_ASM_KEYS.add(trace_key)
                        print("UNINDEXED_ASSEMBLY",
                              trace_key,
                              file=sys.stderr, flush=True)
                    ktab = asm_eligible_two_label(
                        child_count, szr, emb, harr, exreq)
                if trace_level and asm_started:
                    print("ASM_END", (child_count, szr, emb,
                                      harr, exreq), "ROWS", len(ktab),
                          "SECONDS", round(time.perf_counter()
                                           - asm_started, 3), flush=True)
                for (dk, exm, rin, rdk, open_count), amsg in ktab.items():
                    if exm & exreq != exreq:
                        continue
                    if not harr and (rin or rdk):
                        continue
                    for (tgs, qh, opened), msg in slotprod.items():
                        key = (dk, rdk if harr else 0, tgs, qh,
                               opened + open_count)
                        add_scaled(acc, key,
                                   mul(msg, amsg),
                                   wacc * permfac)
                return
            for (s, mtot, ctot, em, r_i) in c._ff_slot_types(
                    szr, mor, chr_, harr):
                desc = (s, mtot, ctot,
                        {"m": 0, "c": 1, "f": 2}[em], r_i)
                if descs and desc < descs[-1]:
                    continue
                nftot = s - mtot - ctot - r_i
                if nftot > fr:
                    continue
                lf = (comb(mor, mtot) * comb(chr_, ctot)
                      * comb(fr, nftot))
                lf *= {"m": mtot, "c": ctot, "f": nftot}[em]
                if not lf:
                    continue
                slot_started = time.perf_counter() if trace_level else 0
                if trace_level:
                    print("SLOT_BEGIN", i, desc, flush=True)
                mapped = mapped_slot(
                    s, mtot, ctot, em, r_i, one_label)
                if trace_level:
                    print("SLOT_END", i, desc, "ROWS", len(mapped),
                          "SECONDS", round(time.perf_counter()
                                           - slot_started, 3), flush=True)
                if not mapped:
                    continue
                embit = int(em in ("m", "c"))
                rec(i + 1, szr - s, mor - mtot,
                    chr_ - ctot, fr - nftot, harr - r_i,
                    emb | (embit << i), exreq | (r_i << i),
                    slots + [mapped], descs + (desc,), wacc * lf)

        rec(0, k, mo, ch, k - mo - ch - har,
            har, 0, 0, [], (), 1)
        denominator = factorial(child_count)
        for key, msg in acc.items():
            divided = []
            for index, value in enumerate(msg):
                q, r = divmod(value, denominator)
                assert r == 0, (k, mo, ch, har, key, index)
                divided.append(q)
            add_scaled(res, key, divided)
        if trace_level:
            print("LEVEL_END", child_count, "ROWS", len(acc),
                  "SECONDS", round(time.perf_counter()
                                   - level_started, 3), flush=True)
    return cleaned(res)


def return_table(m, J, sigma, one_label=False):
    out = {}
    for (d, rd, tgs, qh, opened), msg in level(
            m, sigma, J, 1, one_label).items():
        key = (qh + rd, tuple(sorted(tgs)), opened)
        add_scaled(out, key, msg)
    return cleaned(out)


def root_table(m, J, sigma, one_label=False):
    out = {}
    for (d, rd, tgs, qh, opened), msg in level(
            m - 1, sigma, J, 0, one_label).items():
        assert rd == qh == 0
        if opened:
            continue
        ts = tuple(sorted(t for t, _g in tgs))
        add_scaled(out, ts, msg)
    return cleaned(out)


def reference(m, J, sigma):
    out = {}
    for (qh, tg, fm), weight in c._ffd_M_orbit_table(
            m, J, sigma).items():
        opened = sum(rf for _degree, rf in fm)
        key = (qh, tg, opened)
        add_scaled(out, key, asm_atom(fm), weight)
    return cleaned(out)


def reference_root(m, J, sigma):
    out = {}
    for (ts, degrees), weight in c._ffd_R_orbit_table(
            m, J, sigma).items():
        add_scaled(out, ts,
                   asm_atom(tuple((d, False) for d in degrees)),
                   weight)
    return cleaned(out)


if __name__ == "__main__":
    m, J, sigma = (int(v) for v in sys.argv[1:4])
    root = len(sys.argv) > 4 and sys.argv[4] == "R"
    new_fn = root_table if root else return_table
    old_fn = reference_root if root else reference
    start = time.perf_counter()
    actual = new_fn(m, J, sigma)
    new_elapsed = time.perf_counter() - start
    start = time.perf_counter()
    expected = old_fn(m, J, sigma)
    old_elapsed = time.perf_counter() - start
    assert actual == expected, (m, J, sigma,
                                set(actual) ^ set(expected))
    print("PASS", "root" if root else "return", (m, J, sigma),
          "rows", len(actual),
          "new_seconds", round(new_elapsed, 3),
          "old_seconds", round(old_elapsed, 3))
