"""Recheck the frozen LNF proof scope without redistributing the manuscripts."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from verification_receipt import current_receipt

COMPILER = "470d5ce1400764999581fd26d5d72b00d990b0f4"
IMPORT = re.compile(r"^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)$", re.M)


def replay_plan(here, enum, sources, check, audit_parts):
    modules = {}
    for path, content in sources.items():
        package = here if path.is_relative_to(here) else enum
        name = ".".join(path.relative_to(package).with_suffix("").parts)
        if name in modules:
            raise ValueError(f"Duplicate module {name}")
        imports = [name for line in IMPORT.findall(check.lean_code(content)) for name in line.split()]
        modules[name] = (path, package, imports)
    audit = {part.removesuffix(".lean").replace("/", ".") for part in audit_parts} | {"LNF.Audit"}
    complete, open_nodes, plan = set(), set(), []

    def visit(name):
        if name in complete:
            return
        if name in open_nodes:
            raise ValueError(f"Local import cycle at {name}")
        if name not in modules:
            if name.split(".")[0] in {"Init", "Lean", "Std"}:
                return
            raise ValueError(f"Unresolved local module {name}")
        if name in audit:
            raise ValueError(f"Proof module imports an audit-only module {name}")
        path, package, imports = modules[name]
        open_nodes.add(name)
        for dependency in imports:
            visit(dependency)
        open_nodes.remove(name)
        complete.add(name)
        plan.append((name, path, package))

    for name in sorted(modules.keys() - audit):
        visit(name)
    return plan


def require_ci_cgroup():
    if sys.platform != "linux":
        raise RuntimeError("Run the full public replay in its protected Linux CI job")
    relative, = (line[3:] for line in Path("/proc/self/cgroup").read_text().splitlines()
                 if line.startswith("0::"))
    group = Path("/sys/fs/cgroup") / relative.lstrip("/")
    if not re.fullmatch(r"lnf-ci-[0-9]+-[0-9]+\.service", group.name):
        raise RuntimeError("Missing dedicated LNF CI cgroup")
    limits = [(group / name).read_text().strip() for name in
              ("memory.max", "memory.swap.max", "pids.max")]
    memory, swap, tasks = limits
    if not (memory.isdecimal() and 0 < int(memory) <= 8_000_000_000 and swap == "0"
            and tasks.isdecimal() and 0 < int(tasks) <= 128):
        raise RuntimeError("Missing hard LNF CI memory/swap/task limits")


def run_native(here, plan, audit_paths, check):
    require_ci_cgroup()
    lean = str(Path(check.lake_executable()).with_name("lean"))
    version = subprocess.check_output([lean, "--version"], cwd=here, text=True).strip()
    if "4.35.0-rc3" not in version or COMPILER not in version:
        raise RuntimeError("Unexpected Lean compiler: " + version)
    output = here / ".lake/public-replay"
    output.mkdir(parents=True, exist_ok=False)
    library = output / "lib"
    environment = dict(os.environ, LEAN_PATH=str(library))
    for index, (name, path, package) in enumerate(plan, 1):
        olean = library / path.relative_to(package).with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        print(f"[{index}/{len(plan)}] {name}", flush=True)
        subprocess.run([lean, "-M", "4096", "-j1", str(path.relative_to(package)),
                        "-o", str(olean), "-i", str(olean.with_suffix(".ilean")),
                        "-c", str(olean.with_suffix(".c"))], cwd=package, env=environment, check=True,
                       timeout=1200)
    logs = []
    for part in audit_paths:
        result = subprocess.run([lean, "-M", "4096", "-j1", part], cwd=here, env=environment,
                                stdout=subprocess.PIPE, encoding="utf-8", check=True, timeout=1800)
        (output / Path(part).with_suffix(".log").name).write_text(result.stdout, encoding="utf-8")
        logs.append(result.stdout)
    return "".join(logs)


def main():
    from lnf_formal_layout import formal_root
    from audit_layout import audit_paths, audit_roots, parse_axiom_audit
    import check

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", action="store_true", help="check the frozen source plan, without Lean")
    args = parser.parse_args()

    receipt, errors = current_receipt(public_checkout=True)
    if errors:
        raise ValueError("\n".join(errors))
    here = formal_root()
    sources = check.dependency_sources()
    unchecked = re.compile(
        r"\b(sorry|admit|axiom|native_decide|unsafe|extern)\b|debug\.skipKernelTC|implemented_by"
    )
    for path, content in sources.items():
        if unchecked.search(check.lean_code(content)):
            raise ValueError(f"Unchecked execution construct in {path}")

    parts = audit_paths()
    enum = here.parent.parent / "rfg_enum/formal"
    plan = replay_plan(here, enum, sources, check, parts)
    if args.plan:
        print(json.dumps({"planned_native_modules": len(plan), "audit_parts": parts,
                          "frozen_selectors": len(audit_roots()), "lean_run": False}))
        return
    log = run_native(here, plan, parts, check)
    observed = parse_axiom_audit(log, audit_roots(), check.ALLOWED_AXIOMS)
    expected = {name: set(axioms) for name, axioms in receipt["audited_roots"].items()}
    if {name: set(axioms) for name, axioms in observed.items()} != expected:
        raise ValueError("Fresh LNF audit does not match the frozen selector and axiom sets")
    _, errors = current_receipt(public_checkout=True)
    if errors:
        raise ValueError("Source bindings changed during the replay: " + "; ".join(errors))
    report = {
        "toolchain": receipt["toolchain"],
        "source_fingerprints_matched": len(sources),
        "fresh_audited_roots": len(observed),
        "fresh_compiled_modules": len(plan),
        "manuscript_bytes_checked": False,
    }
    (here / ".lake/public-replay/report.json").write_text(json.dumps(report, indent=2) + "\n",
                                                         encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
