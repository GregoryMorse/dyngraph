"""Package the exact transitive source closure for a fresh LexBFS audit."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


MODULE_NAME = r"[A-Za-z0-9_]+"
IMPORT = re.compile(rf"^public import ({MODULE_NAME}(?:\.{MODULE_NAME})*)[ \t]*$", re.M)
DECLARATION_NAME = rf"{MODULE_NAME}(?:\.{MODULE_NAME})+"
CHECK = re.compile(rf"^#check @({DECLARATION_NAME})[ \t]*$", re.M)
AXIOM_CHECK = re.compile(rf"^#print axioms ({DECLARATION_NAME})[ \t]*$", re.M)
TOOLCHAIN = "leanprover/lean4:v4.35.0-rc3"
FINAL_MODULE = "PaperWholeSpaceMean"
FINAL_THEOREM = "DynamicLexBFS.PaperWholeSpaceMean.initialized_correct_mean"
AUDIT = "LexBFSAudit"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PASSED = "passed_source_bound_types_axioms_imported_kernel"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_module(path):
    raw = path.read_bytes()
    rows = raw.splitlines()
    if not rows or rows[0] != b"module" or len(rows) > 10_000:
        raise ValueError(f"Invalid module header or line limit: {path}")
    text = raw.decode("utf-8").replace("\r\n", "\n")
    if "@[expose] public section" not in text:
        raise ValueError(f"Missing public interface: {path}")
    dependencies = IMPORT.findall(text)
    if len(dependencies) != len(re.findall(r"^(?:(?:public|meta)[ \t]+)*import[ \t]+", text, re.M)):
        raise ValueError(f"Import format differs from the standalone public module format: {path}")
    return raw, dependencies


def payload(paper, audit):
    raw_audit, roots = read_module(audit)
    names = CHECK.findall(raw_audit.decode("utf-8"))
    if names != AXIOM_CHECK.findall(raw_audit.decode("utf-8")) or len(set(names)) != len(names):
        raise ValueError("The checked declarations and axiom checks must match without duplicates")
    if FINAL_MODULE not in roots or FINAL_THEOREM not in names:
        raise ValueError("The audit root must check the whole-history theorem")
    if (paper / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
        raise ValueError("The project and replay toolchain pins differ")
    targets = json.loads((paper / "WHOLE_SPACE_TARGETS.json").read_bytes())
    final = (paper / f"{FINAL_MODULE}.lean").read_text(encoding="utf-8")
    if targets["required_final_header"] not in final:
        raise ValueError("The final theorem header does not match the frozen target")
    if len(roots) != len(set(roots)):
        raise ValueError("Duplicate audit root imports")

    contents = {}
    sources = {}
    pending = set()

    def visit(module):
        if module.split(".")[0] in ("Std", "Init", "Lean") or module in sources:
            return
        if module in pending:
            raise ValueError(f"Cyclic import at {module}")
        choices = (paper / f"{module}.lean", paper / "deps" / f"{module}.lean")
        existing = [path for path in choices if path.is_file()]
        if len(existing) != 1:
            raise ValueError(f"Expected one published source for {module}: {existing}")
        path = existing[0]
        raw, dependencies = read_module(path)
        pending.add(module)
        for dependency in dependencies:
            visit(dependency)
        pending.remove(module)
        sources[module] = {"path": path.relative_to(paper).as_posix(), "sha256": sha(raw)}
        contents[module] = raw

    for module in roots:
        visit(module)

    # These names are read by the driver after all linked roots are available.
    # Keep the audit input order independent of source traversal order.
    declarations = {module: names if module == FINAL_MODULE else [] for module in sources}
    return {
        "schema_version": 1,
        "toolchain": TOOLCHAIN,
        "task": "Fresh LexBFS source, exact type, axiom and imported-kernel replay",
        "roots": roots,
        "dependency_order": list(sources),
        "sources": sources,
        "theorem_names": declarations,
        "source_pairs": {},
        "audit_root_sha256": sha(raw_audit),
    }, contents


def prepare(paper, audit, archive):
    manifest, contents = payload(paper, audit)
    with ZipFile(archive, "x", ZIP_DEFLATED, compresslevel=6) as output:
        for name, raw in (
            ("sources.json", (json.dumps(manifest, indent=2) + "\n").encode()),
            (f"{AUDIT}.lean", audit.read_bytes()),
            *((f"source/{name}.lean", raw) for name, raw in contents.items()),
        ):
            output.writestr(ZipInfo(name), raw, compress_type=ZIP_DEFLATED, compresslevel=6)
    print(f"Prepared {len(contents)} source modules and {sum(map(len, manifest['theorem_names'].values()))} checked declarations")


def linux_guard():
    group, = [line[3:] for line in Path("/proc/self/cgroup").read_text().splitlines()
              if line.startswith("0::")]
    path = Path("/sys/fs/cgroup") / group.lstrip("/")
    if not path.name.startswith("codex-bfs-lex-replay-") or path.suffix != ".service":
        raise RuntimeError("Run replay in its dedicated Linux service")
    memory, swap, tasks = [(path / name).read_text().strip()
                           for name in ("memory.max", "memory.swap.max", "pids.max")]
    if not (memory.isdecimal() and 0 < int(memory) <= 8_000_000_000
            and swap == "0" and tasks.isdecimal() and 0 < int(tasks) <= 64):
        raise RuntimeError("Replay service lacks enforced memory, swap or task limits")
    return {"memory_max": int(memory), "memory_swap_max": int(swap), "tasks_max": int(tasks)}


def replay(archive, output, expected):
    limits = linux_guard()
    output = output.resolve()
    output.mkdir(exist_ok=False, parents=True)
    result = subprocess.check_output(["elan", "run", TOOLCHAIN, "lean", "--version"], text=True)
    version = result.strip()
    if "version 4.35.0-rc3," not in version:
        raise RuntimeError(f"Unexpected Lean compiler: {version}")
    prefix = subprocess.check_output(["elan", "run", TOOLCHAIN, "lean", "--print-prefix"], text=True).strip()
    sysroot = Path(prefix)
    bin_dir = sysroot / "bin"

    with ZipFile(archive) as zipped, tempfile.TemporaryDirectory(prefix="build-", dir=output) as directory:
        build = Path(directory)
        manifest = json.loads(zipped.read("sources.json"))
        modules = manifest["dependency_order"]
        if (manifest["toolchain"] != TOOLCHAIN or manifest.get("reuse_fresh_dependencies")
                or len(set(modules)) != len(modules) or set(modules) != manifest["sources"].keys()):
            raise ValueError("Archive is not a fresh pinned source closure")
        members = ["sources.json", f"{AUDIT}.lean", *(f"source/{name}.lean" for name in modules)]
        if sorted(zipped.namelist()) != sorted(members):
            raise ValueError("Unexpected source archive contents")
        audit = zipped.read(f"{AUDIT}.lean")
        if sha(audit) != manifest["audit_root_sha256"]:
            raise ValueError("The audit module does not match its source hash")
        names = [name for module in modules for name in manifest["theorem_names"][module]]
        if names != CHECK.findall(audit.decode()) or names != AXIOM_CHECK.findall(audit.decode()):
            raise ValueError("Audit names are inconsistent with the source manifest")
        if FINAL_THEOREM not in names:
            raise ValueError("The exact whole-history theorem must be audited")
        for module in modules:
            if not re.fullmatch(MODULE_NAME, module) or module == AUDIT:
                raise ValueError(f"Invalid imported module name: {module}")
            raw = zipped.read(f"source/{module}.lean")
            if sha(raw) != manifest["sources"][module]["sha256"] or len(raw.splitlines()) > 10_000:
                raise ValueError(f"Invalid source bytes: {module}")
            (build / f"{module}.lean").write_bytes(raw)
        if len(audit.splitlines()) > 10_000:
            raise ValueError("The audit root exceeds the Lean source size limit")
        (output / f"{AUDIT}.lean").write_bytes(audit)
        (build / f"{AUDIT}.lean").write_bytes(audit)
        (output / "sources.json").write_bytes(zipped.read("sources.json"))
        env = dict(os.environ, LEAN_SYSROOT=str(sysroot), LEAN_PATH=str(build),
                   PATH=str(bin_dir) + os.pathsep + os.environ.get("PATH", ""))
        compile_args = [str(bin_dir / "lean"), "-j1", "--memory=7168", "-DwarningAsError=true"]

        def checked(command, label):
            completed = subprocess.run(command, cwd=build, env=env, stdout=subprocess.PIPE,
                                       stderr=subprocess.STDOUT, timeout=600)
            if completed.returncode or label in (AUDIT, "kernel"):
                (output / f"{label}.log").write_bytes(completed.stdout)
            completed.check_returncode()
            return completed.stdout

        for number, module in enumerate((*modules, AUDIT), 1):
            if number == 1 or number % 50 == 0 or module == AUDIT:
                print(f"Compiling {number}/{len(modules) + 1} {module}", flush=True)
            check_output = checked([*compile_args, "-o", f"{module}.olean", f"{module}.lean"], module)
        axioms = {}
        for name in names:
            pattern = rf"'{re.escape(name)}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
            found = re.findall(pattern, check_output.decode())
            if len(found) != 1:
                raise ValueError(f"Missing axiom check for {name}")
            used = [entry.strip() for entry in found[0].split(",") if entry.strip()]
            if not set(used) <= ALLOWED_AXIOMS:
                raise ValueError(f"Unexpected axioms for {name}: {used}")
            axioms[name] = used
        kernel = checked([str(bin_dir / "leanchecker"), "--fresh", "--verbose", AUDIT], "kernel")
        record = {
            "status": PASSED,
            "toolchain": TOOLCHAIN,
            "lean_version": version,
            "source_archive_sha256": sha(archive.read_bytes()),
            "audit_root_sha256": sha(audit),
            "sources": manifest["sources"],
            "declarations": names,
            "types_and_axioms_sha256": sha(check_output),
            "axioms": axioms,
            "fresh_source_build": True,
            "fresh_imported_kernel": True,
            "kernel_log_sha256": sha(kernel),
            "limits": limits,
        }
        if expected:
            baseline = json.loads(expected.read_bytes())
            keys = ("status", "toolchain", "lean_version", "audit_root_sha256", "sources",
                    "declarations", "types_and_axioms_sha256", "axioms", "fresh_source_build",
                    "fresh_imported_kernel")
            if any(baseline.get(key) != record[key] for key in keys):
                raise ValueError("Replay differs from the accepted source, type or axiom receipt")
        (output / "receipt.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
        print(f"Fresh kernel accepted {len(names)} declarations from {len(modules)} freshly built modules")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    pack = commands.add_parser("prepare")
    pack.add_argument("paper", type=Path)
    pack.add_argument("audit", type=Path)
    pack.add_argument("archive", type=Path)
    verify = commands.add_parser("replay")
    verify.add_argument("archive", type=Path)
    verify.add_argument("output", type=Path)
    verify.add_argument("--expected", type=Path)
    args = parser.parse_args()
    if args.command == "prepare":
        prepare(args.paper, args.audit, args.archive)
    else:
        replay(args.archive, args.output, args.expected)


if __name__ == "__main__":
    main()
