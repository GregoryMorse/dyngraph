"""Build the ordinary BFS paper roots and audit their exact source closure."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from resource_limits import require_memory_budget

TOOLCHAIN = "leanprover/lean4:v4.35.0-rc3"
IMPORTS = re.compile(r"^public import (\w+)$", re.M)
NAMESPACE = re.compile(r"^namespace ([\w.]+)$", re.M)
THEOREMS = re.compile(r"^theorem (\w+(?:\.\w+)*)", re.M)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def audit_source(roots, names):
    header = "module\n" + "".join("public import " + root + "\n" for root in roots) + "\n@[expose] public section\n"
    return (header + "\nset_option format.width 160\n" +
            "".join("#check @" + name + "\n#print axioms " + name + "\n" for name in names)).encode()


def sources_for(roots):
    sources = {}

    def visit(module):
        if module == "Std" or module.startswith("Std.") or module in sources:
            return
        paths = [HERE / (module + ".lean"), HERE.parent / "paper/deps" / (module + ".lean"),
                 HERE.parent / "paper" / (module + ".lean")]
        path = next(p for p in paths if p.is_file())
        contents = path.read_bytes()
        source = contents.decode()
        assert source.startswith("module\n") and "@[expose] public section" in source
        assert len(source.splitlines()) <= 10000, path
        for dep in IMPORTS.findall(source):
            visit(dep)
        sources[module] = (path, contents)

    for root in roots:
        visit(root)
    return sources


def local_guard():
    require_memory_budget(history=False)


def main(require_guard=local_guard, argv=None):
    require_guard()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("roots", nargs="+")
    parser.add_argument("--compile-only", action="store_true")
    parser.add_argument("--reuse", type=Path, help="Earlier guarded build with matching source hashes")
    args = parser.parse_args(argv)
    assert all(re.fullmatch(r"\w+", root) for root in args.roots)
    reused_from = args.reuse.resolve() if args.reuse else None
    prior = {}
    if reused_from is not None:
        assert reused_from.is_relative_to(ROOT / "tmp")
        prior = json.loads((reused_from / "sources.json").read_bytes())
    target = args.output.resolve()
    assert target.is_relative_to(ROOT / "tmp") and not target.exists()
    target.mkdir(parents=True)
    build = target / "build"
    build.mkdir()
    lean = [shutil.which("lean"), "+" + TOOLCHAIN]
    assert lean[0]
    version = subprocess.check_output([*lean, "--version"], text=True).strip()
    assert "4.35.0-rc3" in version
    sysroot = Path(subprocess.check_output([*lean, "--print-prefix"], text=True).strip())
    checker = sysroot / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_SYSROOT=str(sysroot),
               PATH=str(sysroot / "bin") + os.pathsep + os.environ.get("PATH", ""))

    def call(command, label):
        outcome = subprocess.run(command, cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 timeout=900)
        (target / (label + ".log")).write_bytes(outcome.stdout)
        if outcome.returncode:
            sys.stdout.buffer.write(outcome.stdout)
            sys.stdout.buffer.flush()
            outcome.check_returncode()
        return outcome.stdout

    def compile_module(module):
        call([*lean, "-o", module + ".olean", module + ".lean"], "compile_" + module)

    sources = sources_for(args.roots)
    manifest = {name: {"path": path.relative_to(ROOT).as_posix(), "sha256": digest(contents)}
                for name, (path, contents) in sources.items()}
    (target / "sources.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    names = []
    reused = set()
    for name, (path, contents) in sources.items():
        (build / path.name).write_bytes(contents)
        imports = [dep for dep in IMPORTS.findall(contents.decode()) if dep in sources]
        if (prior.get(name) == manifest[name] and set(imports) <= reused
                and (reused_from / "build" / (name + ".olean")).is_file()):
            for artifact in (reused_from / "build").glob(name + ".olean*"):
                shutil.copyfile(artifact, build / artifact.name)
            reused.add(name)
        else:
            compile_module(name)
        if path.parent == HERE:
            source = contents.decode()
            namespace, = NAMESPACE.findall(source)
            names.extend(namespace + "." + name for name in THEOREMS.findall(source))
    assert len(names) == len(set(names))
    if args.compile_only:
        print(json.dumps(dict(toolchain=version, modules=len(sources), theorems=len(names), status="compile_only")))
        return
    audit = audit_source(args.roots, names)
    (build / "OrdinaryBFSAudit.lean").write_bytes(audit)
    compile_module("OrdinaryBFSAudit")
    output = (target / "compile_OrdinaryBFSAudit.log").read_text(encoding="utf-8")
    axioms = {}
    for name in names:
        found = re.findall("'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))", output)
        assert len(found) == 1, (name, found)
        used = [item.strip() for item in found[0][0].split(",") if item.strip()]
        assert set(used) <= {"propext", "Classical.choice", "Quot.sound"}, (name, used)
        axioms[name] = used
    kernel = call([str(checker), "--fresh", "--verbose", "OrdinaryBFSAudit"], "kernel")
    receipt = dict(status="passed_source_bound_types_axioms_imported_kernel", toolchain=version, roots=args.roots,
                   modules=len(sources), sources=manifest, axioms=axioms,
                   reused_exact_source_modules=sorted(reused), fresh_imported_kernel=True,
                   audit_root_sha256=digest(audit),
                   types_and_axioms_sha256=digest((target / "compile_OrdinaryBFSAudit.log").read_bytes()),
                   kernel_sha256=digest(kernel), whole_paper_verified=False)
    (target / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(dict(toolchain=version, modules=len(sources), theorems=len(names), status=receipt["status"])))


if __name__ == "__main__":
    main()
