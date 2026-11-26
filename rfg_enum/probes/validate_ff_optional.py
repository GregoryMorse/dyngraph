"""Validate the fused optional-mark focus-forest transform."""

from __future__ import annotations

import argparse
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from rfg_enum import core as C


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--through", type=int, default=5)
    parser.add_argument("--extra-through", type=int, default=2)
    args = parser.parse_args()
    checks = 0
    for k in range(args.through + 1):
        for ch in range(k + 1):
            for har in range(2):
                ordinary = k - ch - har
                if ordinary < 0:
                    continue
                fused = C._ff_levelG_optional(k, ch, har)
                for p in range(ordinary + 1):
                    fixed = C._ff_levelG(k, p, ch, har)
                    keys = set(fused) | set(fixed)
                    choose = math.comb(ordinary, p)
                    for key in keys:
                        poly = fused.get(key, ())
                        got = poly[p] if p < len(poly) else 0
                        want = choose * fixed.get(key, 0)
                        assert got == want, (k, ch, har, p, key, got, want)
                    checks += 1
                    fused_q = C._ffd_levelG_f1q_optional(k, ch, har)
                    fixed_q = C._ffd_levelG_f1q(k, p, ch, har)
                    keys_q = set(fused_q) | set(fixed_q)
                    for key in keys_q:
                        poly = fused_q.get(key, ())
                        got = poly[p] if p < len(poly) else 0
                        want = choose * fixed_q.get(key, 0)
                        assert got == want, (
                            "fiber1", k, ch, har, p, key, got, want)
    tower_checks = 0
    for size in range(2, args.through + 1):
        for depth in range(3):
            for em in (0, 1):
                fused = C._ttd_W_f1q_optional(size, em, depth)
                limit = size - 1 if em else size
                for p in range(limit + 1):
                    marks = p + em
                    fixed = C._ttd_W_f1q(size, marks, em, depth)
                    choose = math.comb(size - 1, p) if em else math.comb(size, p)
                    keys = set(fused) | set(fixed)
                    for key in keys:
                        fmass, fsettled, fopens = fused.get(
                            key, ((), (), tuple(() for _ in range(depth))))
                        mass, settled, opens = fixed.get(
                            key, (0, 0, (0,) * depth))
                        got = fmass[p] if p < len(fmass) else 0
                        assert got == choose * mass, (
                            "tower-mass", size, depth, em, p, key,
                            got, choose * mass)
                        got = fsettled[p] if p < len(fsettled) else 0
                        assert got == choose * settled, (
                            "tower-settled", size, depth, em, p, key,
                            got, choose * settled)
                        for i in range(depth):
                            poly = fopens[i]
                            got = poly[p] if p < len(poly) else 0
                            assert got == choose * opens[i], (
                                "tower-open", size, depth, em, p, i, key,
                                got, choose * opens[i])
                    tower_checks += 1
    root_checks = 0
    scalar_checks = 0
    modular_checks = 0
    mod = 2305843009213693951
    for size in range(2, args.through + 2):
        fused = C.count_labeled_core_fiber1_optional(size)
        explicit_signed = 0
        for p in range(1, size):
            got = fused[p] if p < len(fused) else 0
            fixed = C.count_labeled_s_core_fiber1_quotient(size, p + 1)
            want = math.comb(size - 1, p) * fixed
            assert got == want, (
                "root", size, p, got, want)
            explicit_signed += (-1) ** p * math.comb(
                size, p + 1) * fixed
            root_checks += 1
        assert C.count_labeled_core_fiber1_optional_signed(
            size) == explicit_signed, (
                "root-signed", size,
                C.count_labeled_core_fiber1_optional_signed(size),
                explicit_signed)
        evaluations = {}
        modular_evaluations = {}
        for node in C._ttd_fiber1_optional_eval_nodes(size - 1):
            got = C.count_labeled_core_fiber1_optional_eval(size, node)
            want = sum(coefficient * node ** degree
                       for degree, coefficient in enumerate(fused))
            assert got == want, ("scalar-eval", size, node, got, want)
            evaluations[node] = got
            got_mod = C.count_labeled_core_fiber1_optional_eval(
                size, node, mod=mod)
            assert got_mod == got % mod, (
                "scalar-eval-mod", size, node, got_mod, got % mod)
            modular_evaluations[node] = got_mod
            scalar_checks += 1
            modular_checks += 1
        assert C.count_labeled_core_fiber1_optional_signed_eval(
            size, evaluations=evaluations) == explicit_signed, (
                "scalar-signed", size)
        assert C.count_labeled_core_fiber1_optional_signed_eval_mod(
            size, mod, evaluations=modular_evaluations) == explicit_signed % mod, (
                "scalar-signed-mod", size)
    bivariate_checks = 0
    bivariate_scalar_checks = 0
    for size in range(2, args.through + 1):
        for extra in range(args.extra_through + 1):
            fused = C.count_labeled_core_fiber_optional(size, extra)
            explicit_signed = 0
            for p in range(1, size):
                got = fused[p] if p < len(fused) else 0
                fixed = C.count_labeled_s_core_fiber(
                    size, p + 1, extra)
                want = math.comb(size - 1, p) * fixed
                assert got == want, (
                    "bivariate-root", size, extra, p, got, want)
                explicit_signed += (-1) ** p * math.comb(
                    size, p + 1) * fixed
                bivariate_checks += 1
            assert C.count_labeled_core_fiber_optional_signed(
                size, extra) == explicit_signed, (
                    "bivariate-signed", size, extra)
            scalar_values = {}
            scalar_values_mod = {}
            for node in C._ttd_fiber1_optional_eval_nodes(size - 1):
                want = sum(coefficient * node ** degree
                           for degree, coefficient in enumerate(fused))
                got = C.count_labeled_core_fiber_optional_eval(
                    size, extra, node)
                got_mod = C.count_labeled_core_fiber_optional_eval(
                    size, extra, node, mod)
                assert got == want, (
                    "bivariate-scalar", size, extra, node, got, want)
                assert got_mod == want % mod, (
                    "bivariate-scalar-mod", size, extra, node,
                    got_mod, want % mod)
                scalar_values[node] = got
                scalar_values_mod[node] = got_mod
                bivariate_scalar_checks += 1
            assert C.count_labeled_core_fiber_optional_signed_eval(
                size, extra, evaluations=scalar_values) == explicit_signed, (
                    "bivariate-scalar-signed", size, extra)
            assert C.count_labeled_core_fiber_optional_signed_eval(
                size, extra, mod, scalar_values_mod) == explicit_signed % mod, (
                    "bivariate-scalar-signed-mod", size, extra)
    inner_checks = 0
    for size in range(3, args.through + 1):
        for sigma, J, sing in C._ttd_core_fiber1_optional_tasks(size):
            if J != 1:
                continue
            count = C._ttd_core_fiber1_optional_signature_count(
                size, sigma, J, sing)
            for signature_index in range(count):
                got = ()
                for inner in \
                        C._ttd_core_fiber1_optional_signature_inner_tasks(
                            size, sigma, sing):
                    got = C._ff_poly_add(
                        got,
                        C._ttd_core_fiber1_optional_signature_inner_numerator(
                            size, sigma, sing, signature_index, *inner))
                want = C._ttd_core_fiber1_optional_signature_numerator(
                    size, sigma, J, sing, signature_index)
                assert got == want, (
                    "inner-signature", size, sigma, sing, signature_index)
                inner_checks += 1
    print("ALL-OK optional-mark focus and one-label transforms", checks,
          "fixed-mark tables through width", args.through,
          "tower checks", tower_checks, "root checks", root_checks,
          "scalar checks", scalar_checks,
          "modular checks", modular_checks,
          "bivariate checks", bivariate_checks,
          "bivariate scalar checks", bivariate_scalar_checks,
          "extra degree through", args.extra_through,
          "inner signature checks", inner_checks)


if __name__ == "__main__":
    main()
