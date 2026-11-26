"""Experimental two-extra-label tower using colored open-degree messages.

Every settled free belongs to location 0; each open depth bin has a positive
location.  A message contains all placements of zero, one, or two labeled
extra labels, distinguishing two labels on one open vertex from two labels
on different open vertices.  This replaces open-degree multisets in tower
state keys while retaining the existing independent focus tables for now.
"""

from functools import lru_cache
from math import comb, factorial
from pathlib import Path
import hashlib
import json
import os
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core as c
from open_degree_moment_quotient import (
    EMPTY, lift_bin_message, message_for_bins,
    product_message as _product_message,
    settle_bin_message, split_open_bin_message)
from open_degree_packed import to_generic
from ffd_colored_message_quotient import (
    MISSING_ASM_KEYS,
    level as packed_focus_level,
    return_table as packed_return_table,
    root_table as packed_root_table)

DIRECT_FOCUS = "--direct-focus" in sys.argv
ONE_LABEL_ONLY = "--one-label" in sys.argv
MOD = 0


def reduced(value):
    return value % MOD if MOD else value


def reduced_message(message):
    if not MOD:
        return message
    return {key: value % MOD for key, value in message.items()
            if value % MOD}


def first_order(message):
    selected = ({tag: value for tag, value in message.items()
                 if tag[1] == -1} if ONE_LABEL_ONLY else message)
    return reduced_message(selected)


def product_message(left, right):
    return reduced_message(first_order(_product_message(left, right)))


def add(out, key, msg, scale=1):
    if not scale:
        return
    target = out.setdefault(key, {})
    for tag, value in msg.items():
        target[tag] = reduced(target.get(tag, 0) + scale * value)


def clean(out):
    return {key: {tag: value for tag, value in msg.items() if value}
            for key, msg in out.items() if any(msg.values())}


def rename_open_bin(msg, new_location):
    out = {}
    for (a, b, same), value in msg.items():
        key = (new_location if a == 1 else a,
               new_location if b == 1 else b, same)
        out[key] = reduced(out.get(key, 0) + value)
    return reduced_message(out)


def coverage_lift_existing(msg, counts, t, a_h, b_h):
    depth = len(counts) - 1
    out = {}
    for v in range(t + 1):
        factor = ((-1) ** (t - v) * comb(t, v)
                  * 2 ** (v * a_h) * (2 ** v - 1) ** b_h)
        if not factor:
            continue
        cur = msg
        for location, count in enumerate(counts, 1):
            cur = reduced_message(lift_bin_message(
                cur, count, location, v, location == depth + 1))
        cur = reduced_message(settle_bin_message(cur, depth + 1))
        add(out, (), cur, factor)
    return clean(out).get((), {})


@lru_cache(None)
def return_projected(m, J, sigma):
    if DIRECT_FOCUS:
        return {key: reduced_message(first_order(to_generic(vec)))
                for key, vec in
                packed_return_table(
                    m, J, sigma, one_label=ONE_LABEL_ONLY).items()}
    out = {}
    for (qh, tg, fm), weight in c._ffd_M_orbit_table(
            m, J, sigma).items():
        opened = tuple(d for d, rf in fm if rf)
        settled = tuple(d for d, rf in fm if not rf)
        key = (qh, tg, len(opened))
        add(out, key, message_for_bins((opened,), settled), weight)
    return clean(out)


@lru_cache(None)
def root_projected(m, J, sigma):
    if DIRECT_FOCUS:
        return {key: reduced_message(first_order(to_generic(vec)))
                for key, vec in
                packed_root_table(
                    m, J, sigma, one_label=ONE_LABEL_ONLY).items()}
    out = {}
    for (ts, degrees), weight in c._ffd_R_orbit_table(
            m, J, sigma).items():
        add(out, ts, message_for_bins(((),), degrees), weight)
    return clean(out)


@lru_cache(None)
def W(size, em, depth, z):
    out = {}
    for sigma, J, sing in c._ttd_W_f1q_optional_tasks(size, em):
        if os.environ.get("RFG_TRACE_W") and size >= 8:
            print("W_BEGIN", (size, em, depth, z),
                  (sigma, J, sing), flush=True)
        tab = _checkpointed_W_stratum(
            size, em, depth, sigma, J, sing, z)
        if os.environ.get("RFG_TRACE_W") and size >= 8:
            print("W_END", (size, em, depth, z),
                  (sigma, J, sing), "ROWS", len(tab), flush=True)
        for state, msg in tab.items():
            add(out, state, msg)
    return clean(out)


def _checkpointed_W_stratum(size, em, depth, sigma, J, sing, z):
    """Optional exact disk memo for expensive, independently closed cells.

    This is an output cache, never an assumed value: an absent record runs
    the ordinary recurrence, then writes its complete table atomically.
    The arithmetic domain and technology switches are part of the key.
    """
    directory = os.environ.get("RFG_W_CACHE_DIR")
    if not directory or size < 8:
        return W_stratum(size, em, depth, sigma, J, sing, z)
    key = ("moment-v1", size, em, depth, sigma, J, sing, z, MOD,
           DIRECT_FOCUS, ONE_LABEL_ONLY,
           os.environ.get("RFG_FORCE_SHAPE_ELIGIBLE", ""),
           os.environ.get("RFG_SHAPE_MIN_WIDTH", ""))
    digest = hashlib.sha256(json.dumps(key).encode()).hexdigest()
    cache_dir = Path(directory)
    path = cache_dir / ("w_" + digest + ".json")
    if path.exists():
        payload = json.loads(path.read_text(encoding="utf-8"))
        if payload["key"] != list(key):
            raise ValueError(("W checkpoint key mismatch", path))
        return {
            (tuple(hv), tuple(counts)):
            {tuple(tag): value for tag, value in entries}
            for hv, counts, entries in payload["rows"]
        }
    tab = W_stratum(size, em, depth, sigma, J, sing, z)
    payload = {
        "key": key,
        "rows": [[hv, counts, [[tag, value]
                                for tag, value in msg.items()]]
                 for (hv, counts), msg in tab.items()],
    }
    cache_dir.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".tmp." + str(os.getpid()))
    temporary.write_text(json.dumps(payload), encoding="utf-8")
    os.replace(temporary, path)
    return tab


@lru_cache(None)
def child_options_raw(sz, depth, t_c, g_c, z):
    out = {}
    for em_c in (0, 1):
        scale = sz * z if em_c else 1
        if not scale:
            continue
        for (hv, counts), child_msg in W(
                sz, em_c, depth + 1, z).items():
            a_h = sum(hv[:depth])
            b_h = hv[depth]
            a_c = a_h + sum(counts[:depth])
            if int(a_c > 0) != g_c:
                continue
            lifted = coverage_lift_existing(
                child_msg, counts, t_c, a_h, b_h)
            if lifted:
                key = (tuple(hv[:depth]), tuple(counts[:depth]))
                add(out, key, lifted, scale)
    return clean(out)


@lru_cache(None)
def child_options(sz, depth, t_c, g_c, z):
    if z == 0:
        return {}
    raw = child_options_raw(sz, depth, t_c, g_c, z)
    constant = child_options_raw(sz, depth, t_c, g_c, 0)
    out = {}
    for key in set(raw) | set(constant):
        add(out, key, raw.get(key, {}))
        add(out, key, constant.get(key, {}), -1)
    return clean(out)


@lru_cache(None)
def children(sz_tot, J, depth, tg, z):
    state0 = ((0,) * depth, (0,) * depth)
    if J == 0:
        return {state0: {EMPTY: 1}} if sz_tot == 0 else {}
    states = {(sz_tot, state0): {EMPTY: 1}}
    for slot in range(J):
        nxt = {}
        t_c, g_c = tg[slot]
        for (szr, acc), state_msg in states.items():
            for sz in range(2, szr + 1):
                opts = child_options(sz, depth, t_c, g_c, z)
                if not opts:
                    continue
                lfc = comb(szr, sz)
                for (hadd, oadd), option_msg in opts.items():
                    ah, ov = acc
                    nh = tuple(ah[i] + hadd[i] for i in range(depth))
                    no = tuple(ov[i] + oadd[i] for i in range(depth))
                    key = (szr - sz, (nh, no))
                    add(nxt, key, product_message(
                        state_msg, option_msg), lfc)
        states = clean(nxt)
    out = {}
    for (szr, acc), msg in states.items():
        if szr == 0:
            add(out, acc, msg)
    return clean(out)


@lru_cache(None)
def W_stratum(size, em, depth, sigma, J, sing, z):
    if z == 0 and sigma:
        return {}
    if em:
        available = size - 1
        if sigma + sing > available:
            return {}
        root_lf = comb(available, sigma) * comb(
            available - sigma, sing)
        sz_rem = available - sigma - sing
    else:
        ownfree = sing + 1
        if sigma + ownfree > size:
            return {}
        root_lf = (comb(size, sigma) * comb(size - sigma, ownfree)
                   * ownfree)
        sz_rem = size - sigma - ownfree
    if sz_rem < 2 * J or (J == 0 and sz_rem != 0):
        return {}
    m = 1 + sigma + sing + J
    tab = return_projected(m, J, sigma)
    if not tab:
        return {}
    denominator = factorial(J)
    tmp = {}
    for (qh, tg, opened), own_msg in tab.items():
        combs = children(sz_rem, J, depth, tg, z)
        if not combs:
            continue
        if depth == 0:
            if opened:
                continue
            splits = {(): own_msg}
        else:
            renamed = rename_open_bin(own_msg, depth + 1)
            splits = {}
            for (counts, tag), value in split_open_bin_message(
                    renamed, opened, depth + 1,
                    range(1, depth + 1)).items():
                entry = splits.setdefault(counts, {})
                entry[tag] = reduced(entry.get(tag, 0) + value)
        for h in c._sc_hists(qh, depth):
            ways = factorial(qh)
            for x in h:
                ways //= factorial(x)
            factor = root_lf * ways * z ** sigma
            if not factor:
                continue
            for own_counts, split_msg in splits.items():
                for (hv, child_counts), child_msg in combs.items():
                    nh = tuple(h[i] + hv[i] for i in range(depth))
                    no = tuple(own_counts[i] + child_counts[i]
                               for i in range(depth))
                    add(tmp, (nh, no),
                        product_message(split_msg, child_msg), factor)
    out = {}
    for state, msg in tmp.items():
        divided = {}
        for tag, value in msg.items():
            if MOD:
                q = value * pow(denominator, -1, MOD) % MOD
            else:
                q, r = divmod(value, denominator)
                assert r == 0, (size, em, depth, sigma, J, sing,
                                z, state, tag)
            if q:
                divided[tag] = q
        add(out, state, divided)
    return clean(out)


def core_stratum(n, sigma, J, sing, z):
    # Every term in this stratum contains the factor z**sigma.  At the
    # zero interpolation node, avoid constructing its otherwise expensive
    # child tower when that factor already vanishes.
    if z == 0 and sigma:
        return {}
    available = n - 1
    sz_rem = available - sigma - sing
    root_lf = comb(available, sigma) * comb(
        available - sigma, sing)
    m = 1 + sigma + sing + J
    tab = root_projected(m, J, sigma)
    denominator = factorial(J)
    numerator = {}
    for ts, own_msg in tab.items():
        tg = tuple((t, 0) for t in ts)
        for (_hv, _ov), child_msg in children(
                sz_rem, J, 0, tg, z).items():
            add(numerator, (), product_message(
                own_msg, child_msg), root_lf * z ** sigma)
    out = {}
    for tag, value in numerator.get((), {}).items():
        if MOD:
            q = value * pow(denominator, -1, MOD) % MOD
        else:
            q, r = divmod(value, denominator)
            assert r == 0, (n, sigma, J, sing, z, tag)
        if q:
            out[tag] = q
    return out


def evaluate(n, z, extra=2):
    if ONE_LABEL_ONLY and extra > 1:
        raise ValueError("the first-moment focus requires extra <= 1")
    assert c.count_labeled_reducible_strong(2) == 1
    assert c.count_labeled_reducible_strong(3) == 15
    tag = {0: EMPTY, 1: (0, -1, False),
           2: (0, 0, False)}[extra]
    total = 0
    for sigma, J, sing in c._ttd_core_fiber1_optional_tasks(n):
        total = reduced(total + core_stratum(
            n, sigma, J, sing, z).get(tag, 0))
    return total


def clear_evaluation_caches():
    """Release every cache whose value depends on the mark node ``z``.

    A coefficient reconstruction evaluates several distinct nodes.  Retaining
    completed towers for all earlier nodes makes memory grow with the number of
    interpolation points even though no later node reuses them.  The packed
    focus tables and projected M/R tables are independent of ``z`` and are
    deliberately retained.
    """
    for function in (W, W_stratum, child_options, child_options_raw,
                     children):
        function.cache_clear()


def set_modulus(modulus):
    """Select exact integer arithmetic or a prime finite field.

    The modulus is process-global by design: a certificate worker handles one
    prime.  Clear both node-dependent and projected tables before changing the
    arithmetic domain so no cached integer message is reused as a residue (or
    vice versa).
    """
    global MOD
    modulus = int(modulus)
    if modulus < 0:
        raise ValueError(modulus)
    if modulus == MOD:
        return
    clear_evaluation_caches()
    return_projected.cache_clear()
    root_projected.cache_clear()
    MOD = modulus


if __name__ == "__main__":
    n = int(sys.argv[1])
    z = int(sys.argv[2])
    extra = 1 if ONE_LABEL_ONLY else 2
    start = time.perf_counter()
    actual = evaluate(n, z, extra=extra)
    new_elapsed = time.perf_counter() - start
    if "--no-reference" in sys.argv:
        print("EVALUATED", (n, z), actual, "seconds",
              round(new_elapsed, 3))
        if "--stats" in sys.argv:
            for fn in (W, W_stratum, child_options, child_options_raw,
                       children, return_projected, root_projected,
                       packed_focus_level):
                print("CACHE", fn.__name__, fn.cache_info())
            largest = sorted(
                ((len(v), key) for key, v in c._ff_state.items()
                 if isinstance(v, dict)), reverse=True)[:12]
            print("FF_STATE", len(c._ff_state), largest)
            print("MISSING_ASM_KEYS", MISSING_ASM_KEYS)
        raise SystemExit(0)
    start = time.perf_counter()
    expected = c.count_labeled_core_fiber_optional_eval(n, extra, z)
    old_elapsed = time.perf_counter() - start
    assert actual == expected, (n, z, actual, expected)
    print("PASS", (n, z), actual, "new_seconds",
          round(new_elapsed, 3), "old_seconds", round(old_elapsed, 3))
