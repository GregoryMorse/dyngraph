"""Replay the accepted ordinary BFS proof from its frozen source manifest."""
import argparse
import json
from pathlib import Path
import re
import sys

import check


ACCEPTED = check.HERE / "evidence" / "r05-paper-cuts" / "receipt.json"
PASS = "passed_source_bound_types_axioms_imported_kernel"


def frozen_inputs():
    receipt = json.loads(ACCEPTED.read_bytes())
    if (receipt["status"] != PASS or not receipt["fresh_imported_kernel"]
            or receipt["reused_exact_source_modules"]):
        raise ValueError("The frozen receipt does not describe a fresh kernel acceptance")
    if (check.HERE.parent / "lean-toolchain").read_text(encoding="utf-8").strip() != check.TOOLCHAIN:
        raise ValueError("The ordinary verifier and the pinned toolchain disagree")
    modules = check.sources_for(receipt["roots"])
    if len(modules) != receipt["modules"] or modules.keys() != receipt["sources"].keys():
        raise ValueError("The imported source closure differs from the accepted ordinary audit")
    names = []
    for module, (path, raw) in modules.items():
        current = {"path": path.relative_to(check.ROOT).as_posix(), "sha256": check.digest(raw)}
        if current != receipt["sources"][module]:
            raise ValueError(f"Source differs from the accepted ordinary audit: {current['path']}")
        if path.parent == check.HERE:
            text = raw.decode("utf-8")
            namespace, = check.NAMESPACE.findall(text)
            names.extend(namespace + "." + name for name in check.THEOREMS.findall(text))
    if names != list(receipt["axioms"]):
        raise ValueError("The ordinary audit declaration list differs from the accepted list")
    if check.digest(check.audit_source(receipt["roots"], names)) != receipt["audit_root_sha256"]:
        raise ValueError("The generated ordinary audit root differs from its accepted hash")
    return receipt


def github_guard():
    if sys.platform != "linux":
        raise RuntimeError("The CI guard requires the Linux runner")
    group, = (line[3:] for line in Path("/proc/self/cgroup").read_text().splitlines()
              if line.startswith("0::"))
    cgroup = Path("/sys/fs/cgroup") / group.lstrip("/")
    if not re.fullmatch(r"bfs-ordinary-ci-[0-9]+-[0-9]+\.service", cgroup.name):
        raise RuntimeError("Run the ordinary verifier in its dedicated CI service")
    memory = (cgroup / "memory.max").read_text().strip()
    swap = (cgroup / "memory.swap.max").read_text().strip()
    tasks = (cgroup / "pids.max").read_text().strip()
    if not (memory.isdecimal() and 0 < int(memory) <= 8_000_000_000
            and swap == "0" and tasks.isdecimal() and 0 < int(tasks) <= 64):
        raise RuntimeError("The CI service lacks enforced memory, swap or task limits")


def verify_replay(frozen, output):
    raw_receipt = (output / "receipt.json").read_bytes()
    receipt = json.loads(raw_receipt)
    keys = ("roots", "modules", "sources", "audit_root_sha256", "axioms")
    if any(receipt[key] != frozen[key] for key in keys):
        raise ValueError("The fresh replay differs from the frozen audit scope or axioms")
    if (receipt["status"] != PASS or not receipt["fresh_imported_kernel"]
            or receipt["reused_exact_source_modules"]):
        raise ValueError("The ordinary replay did not perform a fresh kernel acceptance")
    toolchain = r"commit ([0-9a-f]+),"
    if re.search(toolchain, receipt["toolchain"]).group(1) != re.search(toolchain, frozen["toolchain"]).group(1):
        raise ValueError("The replay ran a different Lean compiler revision")
    types = (output / "compile_OrdinaryBFSAudit.log").read_bytes().replace(b"\r\n", b"\n")
    if check.digest(types) != frozen["types_and_axioms_sha256"]:
        raise ValueError("The fresh type and axiom output differs from the acceptance record")
    return {
        "status": "fresh_ordinary_replay_matches_frozen_acceptance",
        "frozen_receipt_sha256": check.digest(ACCEPTED.read_bytes()),
        "fresh_receipt_sha256": check.digest(raw_receipt),
        "modules": receipt["modules"],
        "declarations": len(receipt["axioms"]),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--inputs-only", action="store_true", help="Check source and audit-root hashes without invoking Lean")
    mode.add_argument("--ci-output", type=Path, help="Run a clean replay in the guarded GitHub Actions service")
    args = parser.parse_args()
    frozen = frozen_inputs()
    if args.inputs_only:
        print(f"Verified frozen inputs for {frozen['modules']} modules and {len(frozen['axioms'])} declarations.")
        return
    check.main(require_guard=github_guard, argv=[str(args.ci_output), *frozen["roots"]])
    matched = verify_replay(frozen, args.ci_output)
    (args.ci_output / "replay.json").write_text(json.dumps(matched, indent=2) + "\n", encoding="utf-8")
    print("Fresh ordinary BFS replay matches the frozen source, declaration type and axiom evidence.")


if __name__ == "__main__":
    main()
