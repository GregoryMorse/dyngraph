"""Exact modular certificate for the compact two-extra colored tower.

Run from the repository root::

    python -B rfg_enum/probes/fiber2_modular_signed.py N [MODULUS]

The optional-mark polynomial has degree at most ``N-2`` because a positive
fiber needs an unmarked attachment vertex.  The modulus can be a product of
large coprime primes: all interpolation and slot-factorial denominators must
be units modulo it.  A single tower traversal then gives the exact signed
integer when the modulus exceeds twice the graph-theoretic absolute bound.
If omitted, the modulus is constructed from distinct 29-bit primes and that
bound rather than read from a stored frontier certificate.
"""

from pathlib import Path
from math import factorial, gcd, isqrt
import argparse
import json
import os
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core  # noqa: E402
import fiber2_colored_tower as fiber2  # noqa: E402


def _is_prime(value):
    if value < 2:
        return False
    if value % 2 == 0:
        return value == 2
    for divisor in range(3, isqrt(value) + 1, 2):
        if value % divisor == 0:
            return False
    return True


def certificate_modulus(order, prime_bits=29):
    """Choose a reproducible CRT modulus above twice the signed bound."""
    if order < 2 or prime_bits < 3:
        raise ValueError((order, prime_bits))
    bound_exponent = (order + 2) ** 2 + 2 * order
    threshold = 1 << (bound_exponent + 1)
    slot_factorial = factorial(order)
    denominator_product = 1
    for weight in core._ttd_fiber1_optional_integral_weights(order - 2):
        denominator_product *= weight.denominator
    modulus = 1
    primes = []
    candidate = (1 << prime_bits) - 1
    while modulus <= threshold:
        if candidate < 3:
            raise ValueError("not enough primes at the requested bit width")
        if (_is_prime(candidate) and
                gcd(candidate, slot_factorial * denominator_product) == 1):
            primes.append(candidate)
            modulus *= candidate
        candidate -= 2
    return modulus, tuple(primes)


def signed_residue(n, modulus, known_values=None):
    if gcd(modulus, factorial(n)) != 1:
        raise ValueError("slot factorial is not invertible modulo modulus")
    for weight in core._ttd_fiber1_optional_integral_weights(n - 2):
        if gcd(modulus, weight.denominator) != 1:
            raise ValueError("interpolation denominator is not invertible")
    fiber2.DIRECT_FOCUS = True
    fiber2.set_modulus(modulus)
    nodes = core._ttd_fiber1_optional_eval_nodes(n - 2)
    values = dict(known_values or {})
    if set(values) - set(nodes):
        raise ValueError(("unknown interpolation nodes", set(values) - set(nodes)))
    if any(not 0 <= value < modulus for value in values.values()):
        raise ValueError("a known residue is outside the modulus")
    started = time.perf_counter()
    for node in nodes:
        if node in values:
            print("REUSED", node, values[node], flush=True)
            continue
        values[node] = fiber2.evaluate(n, node, extra=2)
        print("NODE", node, values[node], "ELAPSED",
              round(time.perf_counter() - started, 3), flush=True)
        fiber2.clear_evaluation_caches()
    residue = core.count_labeled_core_fiber_optional_signed_eval(
        n, 2, mod=modulus, evaluations=values)
    return residue, time.perf_counter() - started


def checkpoint_evaluations(order, modulus, pattern):
    """Validate complete per-stratum checkpoint files before interpolation.

    ``pattern`` is a path with a ``{node}`` field.  The files contain derived
    stratum values, not a stored sequence term; this is a reproducible way to
    resume a bounded-memory certificate over separate processes.
    """
    tasks = tuple(core._ttd_core_fiber1_optional_tasks(order))
    values = {}
    for node in core._ttd_fiber1_optional_eval_nodes(order - 2):
        path = Path(pattern.format(node=node))
        with path.open(encoding="utf-8") as stream:
            records = [json.loads(line) for line in stream if line.strip()]
        header = {"order": order, "node": node, "modulus": modulus,
                  "task_count": len(tasks)}
        if not records or records[0] != header:
            raise ValueError(("checkpoint header mismatch", path))
        if len(records) != len(tasks) + 1:
            raise ValueError(("incomplete checkpoint", path, len(records)))
        for index, (task, record) in enumerate(zip(tasks, records[1:])):
            if (record.get("index") != index or
                    record.get("task") != list(task) or
                    not isinstance(record.get("value"), int) or
                    not 0 <= record["value"] < modulus):
                raise ValueError(("invalid checkpoint stratum", path, index))
        values[node] = sum(record["value"] for record in records[1:]) % modulus
    return values


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("order", type=int)
    parser.add_argument("modulus", type=int, nargs="?",
                        help="omit to derive a sufficient CRT modulus")
    parser.add_argument("--known", action="append", default=[],
                        metavar="NODE=RESIDUE",
                        help="reuse a completed node from an earlier log")
    parser.add_argument("--checkpoint-pattern", metavar="PATH_WITH_{node}",
                        help="validate and use all per-stratum node checkpoints")
    args = parser.parse_args()
    order, modulus = args.order, args.modulus
    if modulus is None:
        modulus, primes = certificate_modulus(order)
        print("CRT_PRIMES", *primes, flush=True)
    known = (checkpoint_evaluations(order, modulus, args.checkpoint_pattern)
             if args.checkpoint_pattern else {})
    for item in args.known:
        node_text, residue_text = item.split("=", 1)
        node, residue = int(node_text), int(residue_text)
        if node in known:
            raise ValueError(("duplicate interpolation node", node))
        known[node] = residue
    print("PID", os.getpid(), "ORDER", order, "MODULUS", modulus, flush=True)
    answer, elapsed = signed_residue(order, modulus, known_values=known)
    print("RESIDUE", modulus, answer, "SECONDS", round(elapsed, 3), flush=True)
    # A signed core stratum is a sum over at most 2^n selected core subsets
    # of labeled graphs on n+2 vertices.  A further 2^n bounds the choice of
    # distinguished root when n >= 3.  This deliberately loose bound is
    # independent of the colored-tower implementation.
    bound_exponent = (order + 2) ** 2 + 2 * order
    if modulus > (1 << (bound_exponent + 1)):
        exact = answer if answer <= modulus // 2 else answer - modulus
        print("EXACT", exact, "BOUND_EXPONENT", bound_exponent,
              "MODULUS_BITS", modulus.bit_length(), flush=True)
