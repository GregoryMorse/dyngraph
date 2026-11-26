#!/usr/bin/env python3
"""Reconstruct an exact optional-fiber certificate from modular runs."""

from __future__ import annotations

import argparse
import json
import math


def _load(path):
    with open(path, encoding="utf-8") as stream:
        row = json.load(stream)
    mod = int(row.get("mod", 0))
    if mod <= 1 or row.get("method") != "scalar-root-cells-mod":
        raise ValueError((path, "not a modular scalar-root certificate"))
    return row, mod, int(row["signed"])


def _crt(congruences):
    value, modulus = 0, 1
    for prime, residue in congruences:
        if math.gcd(modulus, prime) != 1:
            raise ValueError(("moduli are not pairwise coprime", modulus, prime))
        step = ((residue - value) % prime
                * pow(modulus % prime, -1, prime)) % prime
        value += modulus * step
        modulus *= prime
    if value > modulus // 2:
        value -= modulus
    return value, modulus


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("certificates", nargs="+")
    parser.add_argument("--output")
    args = parser.parse_args()

    loaded = [_load(path) for path in args.certificates]
    ns = {int(row["n"]) for row, _mod, _residue in loaded}
    if len(ns) != 1:
        raise ValueError(("orders differ", sorted(ns)))
    n = ns.pop()
    congruences = [(mod, residue) for _row, mod, residue in loaded]
    if len({mod for mod, _residue in congruences}) != len(congruences):
        raise ValueError("duplicate modulus")
    signed, modulus = _crt(congruences)

    # The one-extra-label objects live on n+1 labeled vertices.  Even if
    # loops are admitted, there are at most 2^((n+1)^2) directed graphs;
    # summing over every possible selected-header subset costs at most 2^n.
    # This intentionally loose bound is independent of the tower grammar.
    bound_exponent = (n + 1) ** 2 + n
    bound = 1 << bound_exponent
    if modulus <= 2 * bound:
        raise ValueError(("CRT range is not yet rigorous", modulus.bit_length(),
                          bound_exponent + 2))
    for prime, residue in congruences:
        assert signed % prime == residue % prime
    payload = {
        "event": "result", "method": "scalar-root-cells-crt", "n": n,
        "signed": str(signed), "crt_modulus": str(modulus),
        "crt_bits": modulus.bit_length(), "bound_exponent": bound_exponent,
        "residues": {str(mod): str(residue)
                     for mod, residue in congruences},
    }
    if args.output:
        with open(args.output, "w", encoding="utf-8") as stream:
            json.dump(payload, stream, sort_keys=True)
            stream.write("\n")
    print(json.dumps(payload, sort_keys=True))


if __name__ == "__main__":
    main()
