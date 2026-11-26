"""Independent dominator controls and seed-free public R_2 prefix audit.

Run from the repository root.  The catalogue is consulted only AFTER the
public program has computed its terms; it never supplies counting inputs.
Use --controls for exhaustive weighted tests through order five, including
all return subsets of every protected terminal at those orders.
"""
import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path
import sys
import time

try:
    import resource
except ImportError:
    resource = None


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def controls(core):
    checked = returned = 0
    terminal_counts = {}
    for n in range(2, 6):
        samples = {(1,) * n}
        if n <= 4:
            for i in range(n):
                samples.add(tuple(2 if j == i else 1 for j in range(n)))
            samples.add(tuple(range(1, n + 1)))
        else:
            samples.add((1, 2, 1, 2, 3))
        samples = sorted(samples)
        totals = [0] * len(samples)
        terminals = [Counter() for _ in samples]
        terminal_count = 0
        for mask in core._iter_masks(n):
            rows = core._rows(mask, n)
            if len(core._mask_sccs(rows, n)) != 1:
                continue
            if not all(core._mask_reducible_dom(mask, n, h) for h in (0, 1)):
                continue
            is_terminal = all(sum(row >> v & 1 for row in rows) >= 2
                              for v in range(2, n))
            if is_terminal:
                terminal_count += 1
                indegrees = [sum(row >> v & 1 for row in rows)
                             for v in range(n)]
                assert indegrees == [1, 1] + [2] * (n - 2)
                assert all(core._mask_reducible_dom(mask, n, h)
                           for h in range(n))
                parent = next(v for v, row in enumerate(rows) if row & 1)
                for subset in range(1, 1 << n):
                    augmented = list(rows) + [1]
                    for v in range(n):
                        if subset >> v & 1:
                            augmented[v] |= 1 << n
                    amask = core._sc_mask(augmented, n + 1)
                    actual = core._mask_reducible_dom(amask, n + 1, 1)
                    assert actual == (subset in (1, 1 << parent))
                    returned += 1
            for i, weights in enumerate(samples):
                value = 1
                for mass, row in zip(weights, rows):
                    value *= ((1 << mass) - 1) ** bin(row).count("1")
                totals[i] += value
                if is_terminal:
                    terminals[i][weights[parent]] += value
        terminal_counts[n] = terminal_count
        for weights, total, terminal in zip(samples, totals, terminals):
            a, b = sorted(weights[:2])
            ordinary = tuple(sorted(weights[2:]))
            assert core._t2m_two(a, b, ordinary) == total, weights
            predicted = core._t2m_two_terminal(weights[0], weights[1], ordinary)
            assert predicted == tuple(sorted(terminal.items())), weights
            checked += 1
    print("PASS_WEIGHTED_DOMINATOR", checked, "RETURN_SUBSETS", returned,
          "TERMINALS", terminal_counts, flush=True)
    return {"weighted_dominator_states": checked,
            "return_subset_checks": returned,
            "terminal_counts": terminal_counts}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", type=Path,
                        default=Path(__file__).resolve().parents[2])
    parser.add_argument("--core", type=Path)
    parser.add_argument("--program", type=Path)
    parser.add_argument("--catalog", type=Path)
    parser.add_argument("--nmax", type=int, default=16)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    directory = args.repository / "rfg_enum"
    core = load(args.core or directory / "core.py", "reference_core")
    result = {"algorithm": "two-protected-root inverse-T2 mass recurrence",
              "offset": 2, "nmax": args.nmax}
    if args.controls:
        result["controls"] = controls(core)
    # Test the actual standalone program in a fresh module, not the warmed
    # production caches used by the independent small controls.
    program_path = args.program or directory / "valid_header_elections.py"
    sys.path.insert(0, str(program_path.parent))
    program = load(program_path, "public_valid_header_program")
    started = time.perf_counter()
    terms = program.valid_header_sequence("labeled_strong_two_valid_headers", args.nmax)
    result["seconds"] = time.perf_counter() - started
    result["terms"] = list(terms)
    result["data_chars"] = len(", ".join(map(str, terms)))
    result["peak_rss_bytes"] = (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024
                                if resource is not None else None)
    catalog = args.catalog or directory / "sequence_data.json"
    known = json.loads(catalog.read_text())["families"]["labeled_strong_two_valid_headers"]["terms"]
    assert list(terms[:len(known)]) == known
    result["prior_terms_matched"] = min(len(terms), len(known))
    print("PASS_PUBLIC_PREFIX", json.dumps(result), flush=True)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
