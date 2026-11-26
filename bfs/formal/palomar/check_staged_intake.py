"""Run the public, static subset of a pinned Palomar intake on local staging trees.

Full `verify_submission.py prepare` clones a public commit. This helper calls
its exact read-only source/metadata/configuration functions before that step.
It does not run protected Comparator, ORCID lookup, or SPDX licence detection.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path


PIN = "14aa8d6b3c2f14a8540605e37144560b9a00e7e7"
ROOT = Path(__file__).resolve().parents[3]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_head(path: Path) -> str:
    return subprocess.check_output(
        ["git", "-C", str(path), "rev-parse", "HEAD"], text=True
    ).strip()


def inspect(name: str, path: Path, expected_head: str, verifier, contract) -> dict:
    source, issues = verifier.inspect_lean_sources(path)
    metadata_path, config_path = path / "formalization.yaml", path / "comparator.json"
    metadata = contract.load_formalization_metadata(metadata_path)
    provenance = contract.normalized_provenance(metadata)
    license_file = verifier.repository_license_file(path)
    config = verifier.load_comparator_config(config_path)
    verifier.validate_preservable_git_checkout(path, f"{name} staged proof source")
    challenge = path / "Challenge.lean"
    challenge_lines = len(challenge.read_text(encoding="utf-8").splitlines())
    checkout_bytes = verifier.tree_size(path)
    toolchain = (path / "lean-toolchain").read_text(encoding="utf-8").strip()
    verifier.supported_toolchain(toolchain)
    head = git_head(path)
    passed = (
        not issues and head == expected_head
        and checkout_bytes <= verifier.MAX_SOURCE_BYTES
        and challenge.stat().st_size <= verifier.MAX_CHALLENGE_BYTES
        and challenge_lines <= verifier.MAX_CHALLENGE_LINES
    )
    return {
        "path": str(path.relative_to(ROOT)).replace("\\", "/"),
        "head": head,
        "expected_head": expected_head,
        "source_requirements": source,
        "source_issues": [str(issue) for issue in issues],
        "metadata_sha256": sha(metadata_path),
        "normalized_mathematical_sources": len(provenance["mathematical_sources"]),
        "review_status": metadata["review"]["status"],
        "license_file": license_file.name,
        "license_sha256": sha(license_file),
        "declared_license": metadata["project"]["license"],
        "comparator_sha256": sha(config_path),
        "theorem_names": len(config["theorem_names"]),
        "definition_names": len(config["definition_names"]),
        "challenge_bytes": challenge.stat().st_size,
        "challenge_lines": challenge_lines,
        "checkout_bytes": checkout_bytes,
        "toolchain": toolchain,
        "static_subset_passed": passed,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verifier", type=Path, required=True)
    parser.add_argument("--ordinary", type=Path, required=True)
    parser.add_argument("--lexbfs", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--staging-receipt", type=Path,
                        default=ROOT / "bfs/formal/palomar/candidate-staging-193.json")
    args = parser.parse_args()
    paths = [args.verifier.resolve(), args.ordinary.resolve(), args.lexbfs.resolve()]
    # The sandbox-created staging trees belong to a different Windows account.
    # Trust only these exact paths for this process, without changing Git config.
    os.environ["GIT_CONFIG_COUNT"] = str(len(paths))
    for index, path in enumerate(paths):
        os.environ[f"GIT_CONFIG_KEY_{index}"] = "safe.directory"
        os.environ[f"GIT_CONFIG_VALUE_{index}"] = str(path)
    if git_head(paths[0]) != PIN:
        raise SystemExit("Palomar verifier is not the pinned commit")
    sys.path.insert(0, str(paths[0]))
    from scripts import submission_contract, verify_submission  # noqa: E402

    staged = json.loads(args.staging_receipt.read_text(encoding="utf-8"))
    projects = {
        name: inspect(name, path, staged["candidates"][name]["local_commit"],
                      verify_submission, submission_contract)
        for name, path in (("ordinary", paths[1]), ("lexbfs", paths[2]))
    }
    result = {
        "palomar_verifier_commit": PIN,
        "checks_called": [
            "inspect_lean_sources", "load_formalization_metadata", "normalized_provenance",
            "repository_license_file", "load_comparator_config",
            "validate_preservable_git_checkout", "tree_size", "supported_toolchain",
        ],
        "projects": projects,
        "scope": "Read-only static intake subset on local clean staging repositories; not the public-clone prepare or protected full verification",
        "not_run": ["public repository clone", "ORCID lookup", "SPDX licence detection",
                    "protected Comparator", "hosted CI"],
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    if not all(item["static_subset_passed"] for item in projects.values()):
        raise SystemExit("staged Palomar static intake subset failed")
    print("ordinary and LexBFS Palomar static intake subset: passed")


if __name__ == "__main__":
    main()
