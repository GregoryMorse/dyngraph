"""Compile local modules sequentially, then run the complete LNF checks.

Invoke ONLY inside memory_exec.py. Lake and a compiler together exceed the
conservative committed-memory budget on this Windows toolchain. This adapter
uses the same pinned Lean compiler and library paths without a resident Lake.
The source scan, admission checks, complete audit-root/axiom checks and
ledger checks retain their policies. Audit chunks are all executed, never
sampled; the revised name parser also preserves apostrophes and Unicode.
A separate manifest makes this verification route explicit.
"""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))

import argparse
import ctypes as C
from ctypes import wintypes as W
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from lnf_formal_layout import formal_root
HERE = formal_root()
REPO = HERE.parent.parent
ENUM = REPO / "rfg_enum/formal"
sys.path.insert(0,str(HERE))
STATE = HERE / ".lake/lean435_serial"
PIN = "leanprover/lean4:v4.35.0-rc3"
COMMIT = "470d5ce1400764999581fd26d5d72b00d990b0f4"


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def write(path, value):
    Path(path).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def require_protection():
    if os.name != "nt":
        raise RuntimeError("Use the Windows memory_exec.py runner; no uncapped fallback.")
    limits = load_module("lnf_memory_limits", HERE / "tools/memory_exec.py")
    kernel = C.WinDLL("kernel32", use_last_error=True)
    current = kernel.GetCurrentProcess
    current.restype = W.HANDLE
    current.argtypes = []
    get_ws = kernel.GetProcessWorkingSetSizeEx
    get_ws.restype = W.BOOL
    get_ws.argtypes = [W.HANDLE, C.POINTER(C.c_size_t), C.POINTER(C.c_size_t), C.POINTER(W.DWORD)]
    low, high, flags = C.c_size_t(), C.c_size_t(), W.DWORD()
    if not get_ws(current(), C.byref(low), C.byref(high), C.byref(flags)):
        raise C.WinError(C.get_last_error())
    if not flags.value & 4 or high.value > limits.MAX_WS:
        raise RuntimeError("Missing hard working-set cap; invoke through memory_exec.py.")
    query = kernel.QueryInformationJobObject
    query.restype = W.BOOL
    query.argtypes = [W.HANDLE, C.c_int, C.c_void_p, W.DWORD, C.c_void_p]
    info = limits.ExtendedLimits()
    if not query(None, 9, C.byref(info), C.sizeof(info), None):
        raise C.WinError(C.get_last_error())
    required_flags = 0x100 | 0x200 | 0x8 | 0x2000
    if (info.basic.flags & required_flags != required_flags or
            not 0 < info.job_memory <= limits.MAX_COMMIT or
            not 0 < info.process_memory <= limits.MAX_COMMIT or
            not 0 < info.basic.active <= limits.MAX_PROCESSES):
        raise RuntimeError("Missing process-tree quotas; refusing verification.")


def main():
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", action="append", default=[])
    parser.add_argument("--require-complete", choices=("reducible", "all"))
    args = parser.parse_args()
    require_protection()
    os.chdir(HERE)
    if (HERE / "lean-toolchain").read_text(encoding="utf-8-sig").strip() != PIN:
        raise RuntimeError("Unexpected LNF toolchain pin.")
    check = load_module("lnf_original_check", HERE / "check.py")
    lake = check.lake_executable()
    lean = str(Path(lake).with_name("lean.exe"))
    version = subprocess.run([lean, "--version"], capture_output=True, text=True,
                             encoding="utf-8", check=True).stdout.strip()
    if "4.35.0-rc3" not in version or COMMIT not in version:
        raise RuntimeError("Requested Lean release/commit not verified: " + version)
    print(version, flush=True)
    os.environ["LEAN_PATH"] = os.pathsep.join(str(root / ".lake/build/lib/lean") for root in (ENUM, HERE))
    sources = check.dependency_sources()
    source_hashes = {str(path): digest(path) for path in sources}
    modules = {}
    for path, content in sources.items():
        package = HERE if path.is_relative_to(HERE) else ENUM
        name = ".".join(path.relative_to(package).with_suffix("").parts)
        imports = [mod for line in re.findall(r"^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)$", check.lean_code(content), re.M)
                   for mod in line.split()]
        modules[name] = (path, package, imports)
    order, seen, visiting = [], set(), set()

    def visit(name):
        if name in seen:
            return
        if name in visiting:
            raise RuntimeError("Local import cycle at " + name)
        if name not in modules:
            if name.startswith(("Init", "Lean", "Std")):
                return
            raise RuntimeError("Unresolved local module " + name)
        visiting.add(name)
        for dependency in modules[name][2]:
            visit(dependency)
        visiting.remove(name)
        seen.add(name)
        order.append(name)

    for name in args.target or sorted(modules):
        visit(name)
    # The unmodified checker's audit invocation elaborates this file once.
    audit_modules={part.removesuffix('.lean').replace('/','.') for part in check.audit_paths()}
    order = [name for name in order if name != "LNF.Audit" and name not in audit_modules]
    STATE.mkdir(parents=True, exist_ok=True)
    cache_path = STATE / "compiled.json"
    cache = read(cache_path) if cache_path.exists() else {"version": version, "modules": {}}
    if cache["version"] != version:
        raise RuntimeError("Unexpected compiler version in serial build cache.")
    completed = []

    def compile_all():
        for index, name in enumerate(order, 1):
            path, package, imports = modules[name]
            relative = path.relative_to(package)
            olean = package / ".lake/build/lib/lean" / relative.with_suffix(".olean")
            ilean = olean.with_suffix(".ilean")
            c_source = package / ".lake/build/ir" / relative.with_suffix(".c")
            for output in (olean, ilean, c_source):
                output.parent.mkdir(parents=True, exist_ok=True)
            command = [lean, "-M", "768", "-j1", str(relative), "-o", str(olean), "-i", str(ilean), "-c", str(c_source)]
            dependencies = {mod: cache["modules"][mod]["outputs"] for mod in imports if mod in modules}
            context = {"source_sha256": source_hashes[str(path)], "dependencies": dependencies,
                       "command": command, "compiler_commit": COMMIT}
            prior = cache["modules"].get(name)
            fresh = (prior and prior["context"] == context and
                     all(Path(output).is_file() and digest(output) == sha for output, sha in prior["outputs"].items()))
            if fresh:
                print(f"[{index}/{len(order)}] Cached {name}", flush=True)
            else:
                print(f"[{index}/{len(order)}] Compile {name}", flush=True)
                log_path = STATE / (name + ".log")
                with log_path.open("w", encoding="utf-8") as log:
                    result = subprocess.run(command, cwd=package, stdout=log, stderr=subprocess.STDOUT,
                                            encoding="utf-8")
                output_text = log_path.read_text(encoding="utf-8")
                if result.returncode:
                    print(output_text, flush=True)
                    raise RuntimeError(f"Lean compilation failed ({result.returncode}) for {name}; see {log_path}")
                if output_text:
                    print(output_text, end="", flush=True)
                outputs = [olean, ilean, c_source] + [p for p in
                    (Path(str(olean) + ".private"), Path(str(olean) + ".server")) if p.is_file()]
                if any(not output.is_file() for output in outputs):
                    raise RuntimeError("Missing compiler output for " + name)
                cache["modules"][name] = {"context": context,
                                          "outputs": {str(output): digest(output) for output in outputs}}
                write(cache_path, cache)
            completed.append(name)
        if any(digest(path) != sha for path, sha in source_hashes.items()):
            raise RuntimeError("Lean sources changed during verification.")
        print(f"Sequential build passed for {len(order)} local modules.", flush=True)
        return ""

    if args.target:
        compile_all()
    else:
        original_run = check.run
        invocations = []
        inventory_command = [sys.executable, str(HERE / "inventory.py"), "--check"]
        if args.require_complete:
            inventory_command += ["--require-complete", args.require_complete]

        def protected_run(command):
            invocations.append(command)
            if command == [lake, "build"]:
                return compile_all()
            if command in [[lake, "env", "lean", part] for part in check.audit_paths()]:
                output = original_run([lean, "-j1", command[-1]])
                (STATE / (Path(command[-1]).stem+"_axiom_audit.log")).write_text(output, encoding="utf-8")
                return output
            if command == inventory_command:
                return original_run(command)
            raise RuntimeError("Unexpected checker subprocess invocation: " + repr(command))

        check.run = protected_run
        sys.argv = [str(HERE / "check.py")]
        if args.require_complete:
            sys.argv += ["--require-complete", args.require_complete]
        check.main()
        if invocations != [[lake, "build"], *[[lake, "env", "lean", part] for part in check.audit_paths()], inventory_command]:
            raise RuntimeError("Unexpected checker invocation sequence.")
    write(STATE / ("target_verification.json" if args.target else "verification_route.json"), {
        "checked_at_utc": datetime.now(timezone.utc).isoformat(), "toolchain": PIN, "version": version,
        "compiler_commit": COMMIT, "targets": args.target, "compiled_modules": completed,
        "source_sha256": source_hashes, "checker_sha256": digest(HERE / "check.py"), "checker_constraints_unchanged": True, "layout_receipt": "tools/layout/organization_20261111.json",
        "verification_route": "sequential direct Lean compilation; unchanged checker checks",
        "all_checker_constraints_run": not args.target, "hard_quotas_verified": True,
        "original_Lake_command_not_used": True,
    })


if __name__ == "__main__":
    main()
