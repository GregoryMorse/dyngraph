"""Extend the whole OEIS catalogue with bounded, exact, resumable b-files.

Run on Linux inside a hard memory/CPU cgroup. Each backend is a fresh process;
terms are emitted immediately, checked against every retained prefix, and saved
before the next term. Interrupted calculations are never reused by another
backend. No cached constant is used to calculate a new term.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
try:
    import resource
except ImportError:
    resource = None
import selectors
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from rfg_enum.core import OEIS_PROPOSALS  # noqa: E402
from rfg_enum import core  # noqa: E402

PRIORITY = "unlabeled_reducible_cfgs_single_sink_loops"
GROUPS = [
    ("priority_reducible_unlabeled", [PRIORITY] + [
        p["key"] for p in OEIS_PROPOSALS
        if p.get("program_family") == "unlabeled_reducible" and p["key"] != PRIORITY]),
    ("labeled_baseline", ["labeled_cfgs", "labeled_cfgs_single_sink"]),
    ("labeled_regions", [p["key"] for p in OEIS_PROPOSALS
                         if p.get("program_family") == "labeled_reducible"]),
    ("everywhere", [p["key"] for p in OEIS_PROPOSALS
                    if p.get("program_family") == "everywhere_reducible"]
                    + ["labeled_reducible_digraphs_every"]),
    ("unrestricted_unlabeled", ["unlabeled_cfgs_loops", "unlabeled_cfgs_single_sink",
                                "unlabeled_cfgs_single_sink_loops", "unlabeled_single_source_sink_loops"]),
    ("unlabeled_species", ["unlabeled_strong_all_valid", "unlabeled_strong_uee"]),
    ("labeled_some", ["labeled_reducible_digraphs_some", "labeled_strong_some_valid_header",
                       "labeled_strong_no_valid_header"]),
    ("labeled_two", ["labeled_strong_two_valid_headers"]),
    ("selfcores", ["labeled_reducible_selfcores"]),
    ("unlabeled_elections", ["unlabeled_reducible_digraphs_some",
                             "unlabeled_reducible_digraphs_some_loops",
                             "unlabeled_reducible_digraphs_every",
                             "unlabeled_reducible_digraphs_every_loops"]),
]

# Keep legacy grouping for saved reports and already-running services.
# Final-pass lanes only pool their actual shared heavy kernels.
POOLED_GROUPS = []
LANE_PARENT = {}
for _name, _keys in GROUPS:
    if _name == "unlabeled_species":
        _lanes = [("unlabeled_all_valid", ["unlabeled_strong_all_valid"]),
                  ("unlabeled_uee", ["unlabeled_strong_uee"])]
    elif _name == "unlabeled_elections":
        _lanes = [("unlabeled_elections_some", [key for key in _keys if "_some" in key]),
                  ("unlabeled_elections_every", [key for key in _keys if "_every" in key])]
    elif _name == "everywhere":
        _lanes = [("everywhere_closed_series", [key for key in _keys
                     if key not in {"labeled_flat_strong", "labeled_reducible_digraphs_every"}]),
                  ("labeled_flat_strong", ["labeled_flat_strong"]),
                  ("labeled_elections_every", ["labeled_reducible_digraphs_every"])]
    else:
        _lanes = [(_name, _keys)]
    POOLED_GROUPS.extend(_lanes)
    LANE_PARENT.update({lane: _name for lane, _ in _lanes})


def selected_groups(keys=None, only=None, pooled=False):
    selected = set(keys.split(",")) if keys else None
    backends = set(only.split(",")) if only else None
    source = POOLED_GROUPS if pooled else GROUPS
    return [(name, [key for key in group if selected is None or key in selected])
            for name, group in source
            if (backends is None or name in backends or (pooled and LANE_PARENT[name] in backends))
            and any(selected is None or key in selected for key in group)]


def pooled_group_budgets(keys=None, only=None, spent=None):
    """One hour per sequence, pooled only within its shared recurrence backend."""
    spent = spent or {}
    known = {name for name, _ in GROUPS + POOLED_GROUPS}
    if set(spent) - known:
        raise ValueError("Unknown backend in prior-time receipt")
    if any(isinstance(value, bool) or not isinstance(value, (int, float))
           or not math.isfinite(value) or value < 0 for value in spent.values()):
        raise ValueError("Prior backend times must be finite nonnegative seconds")
    legacy_sizes = {name: len(group) for name, group in GROUPS}
    sizes = {name: len(group) for name, group in POOLED_GROUPS}
    result = {}
    for name, group in selected_groups(keys, only, pooled=True):
        parent = LANE_PARENT[name]
        prior = spent.get(name, 0.0)
        if parent != name:
            # Old mixed-backend reports did not split their timing. Charge
            # their full elapsed time once, prorated by sequence count.
            prior += spent.get(parent, 0.0) * sizes[name] / legacy_sizes[parent]
        result[name] = max(0.0, 3600 * len(group) - prior)
    return result


def read_pairs(path):
    pairs = []
    if path.exists():
        for line in path.read_text(encoding="ascii").splitlines():
            if line.strip() and not line.startswith("#"):
                parts = line.split()
                if len(parts) != 2:
                    raise ValueError(f"Malformed b-file: {path}")
                pairs.append(tuple(map(int, parts)))
    return pairs


def atomic_bytes(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_bytes(content)
    os.replace(temporary, path)


def atomic_json(path, data):
    atomic_bytes(path, (json.dumps(data, indent=2) + "\n").encode("ascii"))


def render_bfile(key, proposal, values):
    # Upload files are only the sequence's index/value pairs. Repository
    # commands, internal keys and campaign provenance belong in our own report.
    lines = [f"{proposal['offset'] + i} {v}" for i, v in enumerate(values)]
    return ("\n".join(lines) + "\n\n").encode("ascii")


def seed(args):
    catalogue = json.loads((ROOT / "rfg_enum/sequence_data.json").read_text(encoding="utf-8"))
    families = catalogue["families"]
    report = {"created": "2026-10-10", "core_sha256": hashlib.sha256((ROOT / "rfg_enum/core.py").read_bytes()).hexdigest(), "policy": {
        "backend_seconds": args.backend_seconds, "term_seconds": args.term_seconds,
        "total_seconds": args.total_seconds, "worker_address_space_bytes": args.worker_mb * 1_000_000,
        "max_digits": args.max_digits, "max_terms": args.max_terms,
        "max_file_bytes": 8_000_000, "computed_values_are_not_Lean_certificates": True,
        "labeled_capacity_step": args.capacity_step,
        "identity_Burnside_specialization": args.identity_fast,
        "priority_backend_seconds": args.priority_seconds,
        "pooled_hours_per_sequence": 1 if getattr(args, "pooled_sequence_hours", False) else None,
        "prior_backend_seconds": getattr(args, "spent_backend_seconds", {}),
    }, "families": {}, "backends": {}}
    state = {}
    for p in OEIS_PROPOSALS:
        key = p["key"]
        record = families[key]
        if record["offset"] != p["offset"]:
            raise ValueError(f"Catalogue offset mismatch: {key}")
        values = list(map(int, record["terms"]))
        for directory in (ROOT / "oeis", ROOT / "rfg_enum/bfiles", args.output, *(args.seed_output or [])):
            for name in (f"b_{key}.txt", f"b{p['oeis_id'][1:]}.txt" if p.get("oeis_id") else ""):
                if not name:
                    continue
                path = directory / name
                pairs = read_pairs(path)
                if pairs and [n for n, _ in pairs] != list(range(p["offset"], p["offset"] + len(pairs))):
                    raise ValueError(f"Existing b-file offset/gap needs review: {path}")
                incoming = [v for _, v in pairs]
                overlap = min(len(values), len(incoming))
                if values[:overlap] != incoming[:overlap]:
                    raise ValueError(f"Existing b-file prefix mismatch: {path}")
                if len(incoming) > len(values):
                    values = incoming
        if any(v < 0 for v in values):
            raise ValueError(f"Unexpected negative graph count: {key}")
        state[key] = values
        report["families"][key] = {
            "oeis_id": p.get("oeis_id"), "offset": p["offset"], "initial_terms": len(values),
            "terms": len(values), "max_n": p["offset"] + len(values) - 1,
            "new_terms": 0, "recomputed_prefix_terms": 0, "stop": "retained_verified_prefix",
            "known_upload_hold": "published offset correction pending" if p.get("oeis_published_offset") is not None else None,
        }
    keys = [key for _, group in GROUPS for key in group]
    if len(keys) != len(set(keys)) or set(keys) != set(state):
        raise ValueError("Backend grouping does not cover the entire catalogue exactly once")
    return catalogue, state, report


def persist(args, catalogue, state, report, selected=None):
    by_key = {p["key"]: p for p in OEIS_PROPOSALS}
    for key in selected if selected is not None else state:
        p, values = by_key[key], state[key]
        content = render_bfile(key, p, values)
        if len(content) > 8_000_000:
            raise ValueError("b-file exceeds the conservative upload-size cap")
        names = [f"b_{key}.txt"]
        if p.get("oeis_id"):
            names.append(f"b{p['oeis_id'][1:]}.txt")
        for name in names:
            path = args.output / name
            if path.exists() and path.read_bytes() == content:
                continue
            if path.exists():
                backup = args.output / ".bfile_backups_20261010" / name
                if not backup.exists():
                    atomic_bytes(backup, path.read_bytes())
            atomic_bytes(path, content)
        row = report["families"][key]
        row.update(terms=len(values), max_n=p["offset"] + len(values) - 1,
                   new_terms=len(values) - row["initial_terms"],
                   file_sha256=hashlib.sha256(content).hexdigest(),
                   last_digits=len(str(values[-1])) if values else 0)
    atomic_json(args.output / "bfile_campaign_report.json", report)
    enriched = json.loads(json.dumps(catalogue))
    for key, values in state.items():
        enriched["families"][key]["terms"] = values
        enriched["families"][key]["bterms"] = len(values)
        if by_key[key].get("oeis_id"):
            enriched["families"][key]["oeis_id"] = by_key[key]["oeis_id"]
    atomic_json(args.output / "sequence_data.extended.json", enriched)


class TermLimit(Exception):
    pass


def alarm_handler(signum, frame):
    raise TermLimit("term wall-clock budget")


def configure_exact_shortcuts(capacity_step=0, identity_fast=False):
    """Change evaluation scheduling, not recurrences or counted graph classes.

    Identity-permutation fixed counts are precisely the labeled counts. In a
    pointed cycle profile, each 1-cycle denotes one ordinary labeled vertex;
    the distinguished root (and exit, if present) account for the extra 1/2.
    The same rule applies when a recursive region subproblem is an identity.
    """
    if capacity_step:
        def capacity(n):
            limit = max(4, ((n + capacity_step - 1) // capacity_step) * capacity_step)
            return core._reducible_labeled_system_cached(limit)
        core._reducible_labeled_system = capacity
    if identity_fast:
        for name, index, fixed in (("_eq_S", 1, 1), ("_eq_R", 0, 1),
                                   ("_eq_W", 2, 1), ("_eq_R2", 4, 2),
                                   ("_eq_S2", 5, 2)):
            original = getattr(core, name)
            def fixed_count(profile, original=original, index=index, fixed=fixed):
                if all(part == 1 for part in profile):
                    n = len(profile) + fixed
                    return core._reducible_labeled_system(n)[index][n - 1]
                return original(profile)
            setattr(core, name, fixed_count)


def worker(args):
    resource.setrlimit(resource.RLIMIT_AS, (args.worker_mb * 1_000_000,) * 2)
    configure_exact_shortcuts(args.capacity_step, args.identity_fast)
    signal.signal(signal.SIGALRM, alarm_handler)
    group = dict(GROUPS + POOLED_GROUPS)[args.worker]
    if args.keys:
        group = [k for k in group if k in args.keys.split(",")]
    proposals = {p["key"]: p for p in OEIS_PROPOSALS}
    deadline = time.monotonic() + args.backend_seconds
    active = list(group)
    args.output.mkdir(parents=True, exist_ok=True)
    for n in range(min(proposals[k]["offset"] for k in group), args.max_terms + 2):
        for key in list(active):
            p = proposals[key]
            if n < p["offset"]:
                continue
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                print(json.dumps({"stop": "backend_wall_time", "keys": active}), flush=True)
                return
            started = time.monotonic()
            atomic_json(args.output / f"{args.worker}_live.json", {
                "at_key": key, "n": n, "started_unix": time.time(),
                "worker_pid": os.getpid(), "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss})
            try:
                signal.setitimer(signal.ITIMER_REAL, min(args.term_seconds, remaining))
                value = p["fn"](n)
                signal.setitimer(signal.ITIMER_REAL, 0)
                if not isinstance(value, int) or isinstance(value, bool) or value < 0:
                    raise ValueError("Generator did not produce a nonnegative integer")
                if len(str(value)) > args.max_digits:
                    active.remove(key)
                    print(json.dumps({"stop": "digit_limit", "keys": [key], "next_n": n}), flush=True)
                    continue
                print(json.dumps({"key": key, "n": n, "value": value,
                                  "seconds": round(time.monotonic() - started, 6)}), flush=True)
            except Exception as exc:
                signal.setitimer(signal.ITIMER_REAL, 0)
                print(json.dumps({"stop": type(exc).__name__, "keys": active,
                                  "at_key": key, "next_n": n, "diagnostic": str(exc)[:240]}), flush=True)
                return
        if not active:
            return
    print(json.dumps({"stop": "term_count_limit", "keys": active}), flush=True)


def supervise(args):
    catalogue, state, report = seed(args)
    persist(args, catalogue, state, report)
    print(f"Ready priority b-file: {args.output / 'b399674.txt'} ({len(state[PRIORITY])} retained terms)", flush=True)
    if not args.run:
        return
    overall = time.monotonic()
    by_key = {p["key"]: p for p in OEIS_PROPOSALS}
    groups = selected_groups(args.keys, args.only, pooled=args.pooled_sequence_hours)
    pooled = (pooled_group_budgets(args.keys, args.only, args.spent_backend_seconds)
              if args.pooled_sequence_hours else None)
    for group_index, (name, keys) in enumerate(groups):
        available = args.total_seconds - (time.monotonic() - overall)
        if available < 2:
            report["backends"][name] = {"stop": "campaign_wall_time"}
            continue
        # In pooled mode every family has a fixed share; earlier retries are
        # charged against it, and unrelated backends cannot borrow that share.
        requested = (pooled[name] if pooled is not None else
                     args.priority_seconds if name == "priority_reducible_unlabeled" and args.priority_seconds
                     else args.backend_seconds)
        budget = min(requested, available if pooled is not None or group_index == 0
                     else available / (len(groups) - group_index))
        if budget < 2:
            report["backends"][name] = {"seconds": 0, "stop": "allocated_time_already_spent"}
            persist(args, catalogue, state, report)
            continue
        term_budget = budget if pooled is not None else args.term_seconds
        command = [sys.executable, "-u", "-m", "rfg_enum.bfile_campaign", "--worker", name,
                   "--output", str(args.output),
                   "--backend-seconds", str(budget), "--term-seconds", str(term_budget),
                   "--worker-mb", str(args.worker_mb), "--max-digits", str(args.max_digits),
                   "--max-terms", str(args.max_terms)]
        if args.keys:
            command.extend(["--keys", args.keys])
        command.extend(["--capacity-step", str(args.capacity_step)])
        if args.identity_fast:
            command.append("--identity-fast")
        if args.pooled_sequence_hours:
            command.append("--pooled-sequence-hours")
            command.extend(["--only", name])
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=str(ROOT))
        child = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                 bufsize=0, env=env, cwd=ROOT)
        selector = selectors.DefaultSelector()
        selector.register(child.stdout, selectors.EVENT_READ)
        selector.register(child.stderr, selectors.EVENT_READ)
        started = time.monotonic()
        stderr = ""
        buffers = {child.stdout: b"", child.stderr: b""}
        stop = "complete"
        changed = set()
        print(f"BACKEND {name} budget={budget:.1f}s", flush=True)
        try:
            while selector.get_map():
                if time.monotonic() - started > budget + 5:
                    child.kill()
                    stop = "supervisor_wall_time"
                for event, _ in selector.select(timeout=0.5):
                    chunk = os.read(event.fileobj.fileno(), 65536)
                    if not chunk:
                        selector.unregister(event.fileobj)
                        continue
                    if event.fileobj is child.stderr:
                        stderr = (stderr + chunk.decode(errors="replace"))[-2000:]
                        continue
                    buffers[event.fileobj] += chunk
                    lines = buffers[event.fileobj].split(b"\n")
                    buffers[event.fileobj] = lines.pop()
                    for line in lines:
                        item = json.loads(line)
                        if "stop" in item:
                            stop = item["stop"]
                            for key in item["keys"]:
                                report["families"][key]["stop"] = stop
                            continue
                        key, n, value = item["key"], item["n"], item["value"]
                        index = n - by_key[key]["offset"]
                        if index < len(state[key]):
                            if state[key][index] != value:
                                raise ValueError(f"RECOMPUTED PREFIX MISMATCH: {key} n={n}")
                            report["families"][key]["recomputed_prefix_terms"] += 1
                            report["families"][key]["last_recomputed_n"] = n
                            atomic_json(args.output / "bfile_campaign_report.json", report)
                        elif index == len(state[key]):
                            state[key].append(value)
                            changed.add(key)
                            report["families"][key]["stop"] = "computed_exact_extension"
                            persist(args, catalogue, state, report, [key])
                            print(f"EXTEND {key} n={n} digits={len(str(value))} time={item['seconds']:.3f}s", flush=True)
                        else:
                            raise ValueError(f"Nonconsecutive generated term: {key} n={n}")
        finally:
            if child.poll() is None:
                child.kill()
            child.wait()
            selector.close()
        if child.returncode != 0 and stop == "complete":
            stop = f"worker_exit_{child.returncode}"
        if stop != "complete":
            for key in keys:
                if report["families"][key]["stop"] != "digit_limit":
                    report["families"][key]["stop"] = stop
        report["backends"][name] = {"seconds": round(time.monotonic() - started, 3),
                                    "stop": stop, "returncode": child.returncode,
                                    "stderr_tail": stderr, "families_extended": sorted(changed)}
        persist(args, catalogue, state, report)
        print(f"STOP {name} {stop} rc={child.returncode}", flush=True)
    report["elapsed_seconds"] = round(time.monotonic() - overall, 3)
    report["finished"] = True
    persist(args, catalogue, state, report)
    print(f"FINISHED all {len(state)} families; extended {sum(row['new_terms'] > 0 for row in report['families'].values())}", flush=True)


def budget_ceilings(keys):
    """A longer retry is reserved for the explicitly selected contest entry."""
    return (7200, 3600) if keys == PRIORITY else (3600, 1800)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "oeis")
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--worker", choices=sorted({g[0] for g in GROUPS + POOLED_GROUPS}))
    parser.add_argument("--only")
    parser.add_argument("--keys", help="Compute only these comma-separated catalogue keys; retain all other prefixes")
    parser.add_argument("--seed-output", type=Path, action="append",
                        help="Also retain longer checked b-files from another campaign directory")
    parser.add_argument("--capacity-step", type=int, default=0, choices=(0, 4, 8),
                        help="Avoid automatically doubling the labeled table far beyond the requested n")
    parser.add_argument("--identity-fast", action="store_true",
                        help="Evaluate identity-permutation Burnside subproblems with the exact labeled recurrence")
    parser.add_argument("--backend-seconds", type=float, default=600)
    parser.add_argument("--priority-seconds", type=float, default=0,
                        help="Optional larger time budget for the eight A399674-related families")
    parser.add_argument("--term-seconds", type=float, default=120)
    parser.add_argument("--total-seconds", type=float, default=3600)
    parser.add_argument("--worker-mb", type=int, default=350)
    parser.add_argument("--pooled-sequence-hours", action="store_true",
                        help="Budget one hour per selected sequence, pooled only within a shared backend")
    parser.add_argument("--spent-seconds", type=Path,
                        help="JSON of previously spent seconds per backend, deducted from pooled budgets")
    parser.add_argument("--max-digits", type=int, default=990)
    parser.add_argument("--max-terms", type=int, default=10000)
    args = parser.parse_args()
    if os.name != "posix":
        parser.error("Generation requires Linux RLIMIT_AS, SIGALRM and a hard cgroup; seed/install are separate.")
    args.spent_backend_seconds = {}
    if args.spent_seconds:
        if not args.pooled_sequence_hours:
            parser.error("Prior-time receipts require pooled sequence budgets")
        args.spent_backend_seconds = json.loads(args.spent_seconds.read_text())
    try:
        pooled_group_budgets(args.keys, args.only, args.spent_backend_seconds)
    except ValueError as exc:
        parser.error(str(exc))
    backend_ceiling, term_ceiling = budget_ceilings(args.keys)
    total_ceiling = 14400
    if args.pooled_sequence_hours:
        selected = selected_groups(args.keys, args.only, pooled=True)
        backend_ceiling = term_ceiling = max((3600 * len(group) for _, group in selected), default=0)
        total_ceiling = sum(3600 * len(group) for _, group in selected)
    if (not 1 <= args.worker_mb <= 26000 or not 0 < args.backend_seconds <= backend_ceiling
            or not 0 <= args.priority_seconds <= backend_ceiling or not 0 < args.total_seconds <= total_ceiling
            or not 0 < args.term_seconds <= term_ceiling):
        parser.error("Server ceilings: 26 GB per worker and four hours overall; "
                     "normally one hour per backend and 30 minutes per term; "
                     "A399674-only retry permits two hours per backend and one hour per term. "
                     "Pooled mode permits exactly one hour per selected sequence across its shared backend.")
    if args.keys and not set(args.keys.split(",")).issubset(p["key"] for p in OEIS_PROPOSALS):
        parser.error("Unknown catalogue key")
    if args.only and not set(args.only.split(",")).issubset(name for name, _ in GROUPS + POOLED_GROUPS):
        parser.error("Unknown backend")
    if args.run or args.worker:
        membership = next(line.split(":", 2)[2] for line in Path("/proc/self/cgroup").read_text().splitlines() if line.startswith("0:"))
        scope = Path("/sys/fs/cgroup") / membership.lstrip("/")
        limit = (scope / "memory.max").read_text().strip()
        if limit == "max" or int(limit) > 28_000_000_000 or int(limit) < args.worker_mb * 1_000_000:
            parser.error("Generation requires a hard cgroup cap between worker size and 28 GB")
        if (scope / "memory.swap.max").read_text().strip() != "0":
            parser.error("Swap must be disabled")
    lease = None
    if args.run and args.worker_mb > 10000:
        import fcntl
        lease = (ROOT / ".large_bfile_campaign.lock").open("a")
        try:
            fcntl.flock(lease, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            parser.error("Another large b-file campaign owns the aggregate memory budget")
    try:
        worker(args) if args.worker else supervise(args)
    finally:
        if lease is not None:
            lease.close()


if __name__ == "__main__":
    main()
