"""Serial clean verification of the separate enum module-system export.

Local invocation must use the existing Windows process-tree memory guard.
Remote invocation requires an independently installed cgroup cap (<=8 GiB,
no swap). Neither mode runs an agent, installs tools, or weakens proof checks.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
COMPILER = "470d5ce1400764999581fd26d5d72b00d990b0f4"
REPORT_SHA = "87c73987353f85dca25a0537009227dcbda66a0c1f08b47d5d1091ac55561673"
AUDIT_NAMES_SHA = "c84dfe15e01b809416a68f73f14e404112136a0819aafb6fa5b82f5835751410"


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024*1024), b""):
            digest.update(block)
    return digest.hexdigest()


def checked_package_inputs(root, generated):
    """Bind both the migration baseline and the active release configuration."""
    configs = ("lakefile.toml", "lake-manifest.json")
    active = (root / "palomar/ACTIVE_RELEASE.json").is_file()
    checks = {}
    if active:
        sys.path.insert(0, str(root.parent.parent))
        try:
            from rfg_enum.formal_build_provenance import verified_build_configuration
            from rfg_enum.formal_evidence import FORMAL
            if FORMAL.resolve() != root:
                raise ValueError("The active release rules must resolve to this proof package")
            provenance = verified_build_configuration(root, generated)
        finally:
            sys.path.pop(0)
        checks.update((root / name, provenance["current_configs_sha256"][name])
                      for name in configs)
        checks[root / "palomar/ACTIVE_RELEASE.json"] = sha(root / "palomar/ACTIVE_RELEASE.json")
    for name, expected in generated.items():
        path = (root / "evidence/port_config" / (name + ".txt")
                if active and name in configs else root / name)
        checks[path] = expected
    for path, expected in checks.items():
        if sha(path) != expected:
            raise ValueError("Changed generated package source: " + str(path.relative_to(root)))
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--target", action="append")
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--require-cgroup", action="store_true")
    parser.add_argument("--memory-mib", type=int, default=2048)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.memory_mib <= 4096 or not 1 <= args.threads <= 4:
        raise ValueError("Compiler limits may not exceed 4096 MiB and four threads")
    if sys.platform == "win32" and not args.plan and not args.target:
        raise ValueError("Do not run a full local Windows rebuild; use the capped server or final CI")
    root = args.root.resolve()
    manifest = json.loads((root / "PORT_MANIFEST.json").read_text())
    if manifest["original_report_sha256"] != REPORT_SHA:
        raise ValueError("Independent proof baseline changed")
    names = manifest["original_public_audit_names"]
    if len(names) != len(set(names)) or len(names) != 93883 or hashlib.sha256("\n".join(names).encode()).hexdigest() != AUDIT_NAMES_SHA:
        raise ValueError("The original complete public-declaration audit was changed")
    manifest_sha = sha(root / "PORT_MANIFEST.json")
    package_inputs = checked_package_inputs(root, manifest["generated_sha256"])
    sources = {p.stem: p for p in root.glob("*.lean") if not p.stem.startswith("Challenge")}
    deps = {}
    for name, path in sources.items():
        source = path.read_text(encoding="utf-8")
        if not source.startswith("module\n") or len(source.splitlines()) > 10000:
            raise ValueError("Module/file-size check failed: " + name)
        # Explicit admissions are forbidden in every proof source. Challenge
        # declarations are never imported into the proof build.
        if re.search(r"(?m)^\s*(?:axiom|sorry|admit)\b|\b(?:native_decide|Lean\.ofReduceBool)\b", source):
            raise ValueError("Admission/native bridge in proof source: " + name)
        deps[name] = set()
        for imp in re.findall(r"(?m)^(?:public )?(?:meta )?import (?:all )?(\S+)", source):
            if imp in sources:
                deps[name].add(imp)
            elif imp.split(".")[0] not in {"Init", "Std", "Lean", "Lake"}:
                raise ValueError(f"Unaccounted import {imp} in {name}")
    selected = set()
    def select(name):
        if name not in sources:
            raise ValueError("Missing requested module " + name)
        if name not in selected:
            selected.add(name)
            for dep in deps[name]:
                select(dep)
    if args.target:
        for name in args.target:
            select(name)
    else:
        selected = set(sources)
    degrees = {name: len(deps[name] & selected) for name in selected}
    children = {name: [] for name in selected}
    for name in selected:
        for dep in deps[name]:
            if dep in selected:
                children[dep].append(name)
    ready = [name for name in selected if not degrees[name]]
    heapq.heapify(ready)
    order = []
    while ready:
        name = heapq.heappop(ready)
        order.append(name)
        for child in children[name]:
            degrees[child] -= 1
            if not degrees[child]:
                heapq.heappush(ready, child)
    if len(order) != len(selected):
        raise ValueError("Import cycle")
    profile = "active-release" if root / "palomar/ACTIVE_RELEASE.json" in package_inputs else "migration"
    if args.plan:
        print(json.dumps({"modules": len(order), "first": order[:15],
                          "configuration_profile": profile, "kernel_verified": False}))
        return 0
    cap = None
    if args.require_cgroup:
        if sys.platform != "linux":
            raise ValueError("Cgroup mode requires Linux")
        relative = next(line.split(":", 2)[2] for line in Path("/proc/self/cgroup").read_text().splitlines() if line.startswith("0::"))
        group = Path("/sys/fs/cgroup") / relative.lstrip("/")
        maximum = (group / "memory.max").read_text().strip()
        swap = (group / "memory.swap.max").read_text().strip()
        if maximum == "max" or int(maximum) > 8*1024**3 or swap != "0":
            raise ValueError("Required aggregate 8 GiB/no-swap cgroup cap is absent")
        cap = {"group": str(group), "memory_max": int(maximum), "swap_max": int(swap)}
    lean = shutil.which(args.lean)
    if not lean:
        raise ValueError("Pinned compiler is not installed")
    version = subprocess.check_output([lean, "--version"], cwd=root, text=True).strip()
    if "4.35.0-rc3" not in version or COMPILER not in version:
        raise ValueError("Incorrect compiler: " + version)
    output = root / ".lake/publication-port"
    output.mkdir(parents=True, exist_ok=True)
    library = output / "lib"
    library.mkdir(exist_ok=True)
    state_file = output / "report.json"
    source_hashes = {name: sha(sources[name]) for name in order}
    state = {"success": False, "lean": version, "source_hashes": source_hashes,
             "modules": len(order), "completed": [], "cgroup": cap,
             "memory_mib": args.memory_mib, "threads": args.threads,
             "parallel_compilers": 1, "started": time.time(), "full_corpus": not bool(args.target),
             "official_Palomar_verified": False, "configuration_profile": profile,
             "lake_configuration_sha256": {
                 name: package_inputs[root / name] for name in ("lakefile.toml", "lake-manifest.json")}}
    if args.resume and state_file.exists():
        previous = json.loads(state_file.read_text())
        previous_names, current_names = set(previous["source_hashes"]), set(source_hashes)
        retired = {f"CompleteAuditPart{i:02}" for i in range(1,14)}
        if (previous["lean"] != version or current_names-previous_names or
                not previous_names-current_names <= retired):
            raise ValueError("Resume changed mathematical module set/compiler; require a fresh build")
        invalid = {name for name in order if previous["source_hashes"][name] != source_hashes[name]}
        changed = sorted(invalid)
        queue = list(invalid)
        while queue:
            for child in children[queue.pop()]:
                if child not in invalid:
                    invalid.add(child)
                    queue.append(child)
        state["completed"] = [name for name in previous["completed"] if name in current_names and name not in invalid]
        state["resume"] = {"previous_started": previous["started"],
                           "changed_sources": changed, "invalidated_modules": len(invalid),
                           "reused_same_source_and_dependency_closure": len(state["completed"])}
        state["resume"]["retired_diagnostic_modules_only"] = sorted(previous_names-current_names)
        for name in state["completed"]:
            if not (library / (name+".olean")).is_file():
                raise ValueError("Missing previously checked output: " + name)
    elif any(library.iterdir()):
        raise ValueError("Fresh build requested but outputs already exist")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(library)
    def save():
        state_file.write_text(json.dumps(state, indent=2)+"\n")
    save()
    try:
        for i, name in enumerate(order, 1):
            if name in state["completed"]:
                continue
            state["current"] = name
            save()
            with (output / (name+".log")).open("w", encoding="utf-8") as log:
                command = [lean, "-M"+str(args.memory_mib), "-j"+str(args.threads),
                           "--root="+str(root), str(sources[name]),
                           "-o", str(library / (name+".olean")), "-i", str(library / (name+".ilean"))]
                result = subprocess.run(command, cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT, timeout=1200)
            if result.returncode:
                state["failed"] = name
                print((output / (name+".log")).read_text(encoding="utf-8", errors="replace")[-16000:], flush=True)
                raise RuntimeError(f"Compiler failed ({result.returncode}): {name}")
            state["completed"].append(name)
            print(f"{i}/{len(order)} {name}", flush=True)
            save()
            if i % 50 == 0:
                size = sum(p.stat().st_size for p in root.rglob("*") if p.is_file())
                state["workspace_bytes"] = size
                if size > 6*1024**3:
                    raise RuntimeError("Owned publication workspace exceeded its 6 GiB disk guard")
        if not args.target:
            audit_file = output / "actual-environment-axioms.json"
            audit = json.loads(audit_file.read_text())
            rows = audit["declarations"]
            actual_names = [row["name"] for row in rows]
            if len(actual_names) != len(set(actual_names)) or not rows:
                raise ValueError("Empty or duplicated current axiom inventory")
            if audit["unexpected_axiom_declarations"] or audit["semantic_proof_names_missing"]:
                raise ValueError("Unexpected axioms or absent substantive theorems")
            if any(not set(row["axioms"]) <= ALLOWED for row in rows):
                raise ValueError("Unexpected axiom in actual declaration inventory")
            if not set(manifest["semantic_proof_names"]) <= set(actual_names):
                raise ValueError("Original substantive theorem inventory not covered")
            state["complete_actual_axiom_audit"] = {
                "observed": len(rows), "unexpected_axioms": 0,
                "semantic_proof_names": len(manifest["semantic_proof_names"]),
                "semantic_proof_names_missing": 0, "inventory_sha256": sha(audit_file),
                "legacy_selector_list_preserved": True,
                "literal_identity_of_compiler_regenerated_auxiliaries_claimed": False}
        if (sha(root / "PORT_MANIFEST.json") != manifest_sha
                or any(sha(path) != expected for path, expected in package_inputs.items())
                or any(sha(sources[name]) != source_hashes[name] for name in order)):
            raise ValueError("Package inputs changed during verification")
        state["success"] = True
        state["finished"] = time.time()
    finally:
        save()
    print(json.dumps({key: value for key, value in state.items() if key not in {"source_hashes", "completed"}}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
