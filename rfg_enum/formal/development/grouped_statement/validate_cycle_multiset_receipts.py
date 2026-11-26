"""Validate exact-source evidence for the supporting multiset interface."""
from pathlib import Path
import argparse
import hashlib
import json

ROOT = Path(__file__).resolve().parent
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}


def read_payload():
    directory = ROOT / "multisets"
    files = {"build": "BUILD_REPORT.json", "comparison": "COMPARISON.json",
        "bridge": "BRIDGE_VERIFICATION.json", "config": "comparator.json",
        "constraints": "CONSTRAINED_IMPLEMENTATIONS.json", "audit": "STATEMENT_DEPENDENCIES.json"}
    return {name: json.loads((directory / path).read_text(encoding="utf-8"))
        for name, path in files.items()} | {
        "replay": (directory / "KERNEL_REPLAY.txt").read_text(encoding="utf-8")}


def validate(formal, payload=None):
    payload = read_payload() if payload is None else payload
    build, comparison, bridge, config, constraints, audit = (
        payload[name] for name in ("build", "comparison", "bridge", "config", "constraints", "audit"))
    sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    directory = ROOT / "multisets"
    claim = directory / "MultisetChallenge.lean"
    assert build["whole_paper_complete"] is False and comparison["whole_paper_complete"] is False
    assert build["sha256"] == sha(claim)
    assert build["lines"] == len(claim.read_bytes().splitlines()) <= 1000
    assert build["bytes"] == claim.stat().st_size <= 102400
    assert build["unconstrained_computational_definition_holes"] == 0
    assert build["fully_constrained_constructors"] == 2
    for relative, digest in build["inputs"].items():
        assert not Path(relative).is_absolute() and ".." not in Path(relative).parts
        path = formal / relative
        if not path.is_file():
            path = ROOT / relative
        assert sha(path) == digest, ("Stale extraction input", relative)
    assert config["challenge_module"] == "MultisetChallenge"
    assert config["solution_module"] == "MultisetSolution"
    assert set(config["permitted_axioms"]) == PERMITTED
    assert len(config["theorem_names"]) == build["theorem_targets"] == 16
    expected = {"ReducibleFlow.Statement.numericCycleFinsupp": [
        "ReducibleFlow.Statement.numeric_cycle_finsupp_values",
        "ReducibleFlow.Statement.numeric_cycle_finsupp_unique"],
        "ReducibleFlow.Statement.multisetNumericProfile": [
            "ReducibleFlow.Statement.multiset_numeric_profile_fields"]}
    assert constraints == expected and set(config["definition_names"]) == set(expected)
    assert all(name in config["theorem_names"] for values in expected.values() for name in values)
    assert comparison["success"] is True and bridge["success"] is True
    assert comparison["verifier_sha256"] == sha(ROOT / "verify_cycle_multiset_fragment.py")
    assert comparison["nanoda_sha256"] == "8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8"
    assert comparison["cli_source_sha256"] == "55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b"
    protected = comparison["protected_comparator"]
    assert {key: value for key, value in protected.items() if key != "external_kernels"} == config
    assert set(protected["external_kernels"]) == {"nanoda"}
    assert len(protected["external_kernels"]["nanoda"]) == 1
    assert protected["external_kernels"]["nanoda"][0].endswith("/bin/nanoda_bin")
    assert 0 < int(comparison["limits"]["memory.max"]) <= 8 * 1024**3
    assert comparison["limits"]["memory.swap.max"] == "0"
    assert 0 < int(comparison["limits"]["pids.max"]) <= 64
    assert [row["executable"] for row in comparison["commands"]] == ["lean"] * 7 + ["leanexport"] * 2 + ["lake"]
    assert all(row["exit_code"] == 0 for row in comparison["commands"])
    aliases = {"multiset-comparator.json": "comparator.json", "multiset-build-report.json": "BUILD_REPORT.json",
        "multiset-constraints.json": "CONSTRAINED_IMPLEMENTATIONS.json"}
    for name, digest in comparison["sources"].items():
        path = directory / aliases.get(name, name)
        if not path.is_file():
            path = ROOT / name
        assert sha(path) == digest, ("Stale verified source", name)
    assert audit["whole_paper_complete"] is False and audit["permitted_axioms_only"] is True
    assert len(audit["roots"]) == len(audit["root_axioms"]) == 14
    assert {row["name"] for row in audit["root_axioms"]} == set(audit["roots"])
    assert set(audit["roots"]) <= set(config["theorem_names"])
    assert all(set(row["axioms"]) <= PERMITTED for row in audit["root_axioms"])
    for marker in ("nanoda kernel accepts the solution", "Lean default kernel accepts the solution",
                   "Your solution is okay!"):
        assert marker in payload["replay"], marker
    return dict(success=True, whole_paper_complete=False, lines=build["lines"], bytes=build["bytes"],
        theorem_targets=16, fully_constrained_constructors=2, prohibited_axioms=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(validate(args.formal.resolve()), indent=2))
