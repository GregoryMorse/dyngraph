"""Protected Comparator and independent-kernel check of the multiset bridge.

This report certifies this supporting interface only, never whole-paper closure.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import resource
import subprocess
import time

root = Path(__file__).resolve().parent
toolchain = Path("/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/"
                 "toolchain/lean-4.35.0-rc3-linux")
cg = next(line.split("::", 1)[1] for line in Path("/proc/self/cgroup").read_text().splitlines()
          if line.startswith("0::"))
cgroup = Path("/sys/fs/cgroup") / cg.lstrip("/")
limits = {key: (cgroup / key).read_text().strip()
          for key in ("memory.max", "memory.swap.max", "pids.max")}
assert limits["memory.max"] != "max" and int(limits["memory.max"]) <= 8 * 1024**3
assert limits["memory.swap.max"] == "0"
assert limits["pids.max"] != "max" and int(limits["pids.max"]) <= 64
resource.setrlimit(resource.RLIMIT_STACK, (1024**3, 1024**3))
resource.setrlimit(resource.RLIMIT_FSIZE, (256 * 1024**2, 256 * 1024**2))
build = json.loads((root / "multiset-build-report.json").read_text())
claim = (root / "MultisetChallenge.lean").read_bytes()
assert hashlib.sha256(claim).hexdigest() == build["sha256"]
assert len(claim.splitlines()) == build["lines"] <= 1000
assert len(claim) == build["bytes"] <= 102400
assert build["unconstrained_computational_definition_holes"] == 0
assert build["fully_constrained_constructors"] == 2
config = json.loads((root / "multiset-comparator.json").read_text())
assert config["challenge_module"] == "MultisetChallenge"
assert config["solution_module"] == "MultisetSolution"
assert config.get("definition_names") == ["ReducibleFlow.Statement.numericCycleFinsupp",
    "ReducibleFlow.Statement.multisetNumericProfile"]
assert len(config["theorem_names"]) == build["theorem_targets"] == 16
constraints = json.loads((root / "multiset-constraints.json").read_text())
assert constraints == {"ReducibleFlow.Statement.numericCycleFinsupp": [
    "ReducibleFlow.Statement.numeric_cycle_finsupp_values",
    "ReducibleFlow.Statement.numeric_cycle_finsupp_unique"],
    "ReducibleFlow.Statement.multisetNumericProfile": [
        "ReducibleFlow.Statement.multiset_numeric_profile_fields"]}
assert all(name in config["theorem_names"] for values in constraints.values() for name in values)
assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
nanoda = toolchain / "bin/nanoda_bin"
nanoda_sha = hashlib.sha256(nanoda.read_bytes()).hexdigest()
assert nanoda_sha == "8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8"
protected = {**config, "external_kernels": {"nanoda": [str(nanoda)]}}
(root / "protected-multiset-comparator.json").write_text(json.dumps(protected, indent=2) + "\n")
cli = toolchain / "src/lean/lake/Lake/CLI/Check.lean"
cli_sha = hashlib.sha256(cli.read_bytes()).hexdigest()
assert cli_sha == "55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b"
text = cli.read_text()
primitives = text[text.index("def primitiveTargets"):text.index("def builtinTargets")]
primitives = re.findall(r"``([\w.]+)", re.sub(r"--[^\n]*", "", primitives))
assert len(primitives) == 26
targets = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] + config["theorem_names"]
targets += config["permitted_axioms"] + primitives
targets += config["definition_names"]
environment = os.environ.copy()
environment["LEAN_PATH"] = ":".join(map(str, [root / "package-build", root / "mathlib-build",
    Path("/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib")]))
environment["PATH"] = str(toolchain / "bin") + ":" + environment.get("PATH", "")
sources = ["CycleMultisetModels.lean", "CycleMultisetBridge.lean", "CycleMultisetSums.lean",
    "CycleMultisetArithmetic.lean", "InspectCycleMultiset.lean", "MultisetChallenge.lean",
    "MultisetSolution.lean", "multiset-comparator.json", "multiset-build-report.json",
    "multiset-constraints.json"]
report = dict(success=False, whole_paper_complete=False, started=time.time(), limits=limits,
    cli_source_sha256=cli_sha, nanoda_sha256=nanoda_sha,
    verifier_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    sources={name: hashlib.sha256((root / name).read_bytes()).hexdigest() for name in sources},
    protected_comparator=protected, commands=[])
commands = []
for name in ["CycleMultisetModels", "CycleMultisetBridge", "CycleMultisetSums",
             "CycleMultisetArithmetic", "InspectCycleMultiset", "MultisetChallenge", "MultisetSolution"]:
    commands.append(([str(toolchain / "bin/lean"), "-M", "5500", "-j", "1", "-o",
        str(root / "package-build" / (name + ".olean")), str(root / (name + ".lean"))],
        root / (name + ".log")))
for name in ["MultisetChallenge", "MultisetSolution"]:
    commands.append(([str(toolchain / "bin/leanexport"), name, "--", *targets],
                     root / (name + ".ndjson")))
commands.append(([str(toolchain / "bin/lake"), "comparator",
    "--config=" + str(root / "protected-multiset-comparator.json"),
    "--challenge-from-export=" + str(root / "MultisetChallenge.ndjson"),
    "--solution-from-export=" + str(root / "MultisetSolution.ndjson")], root / "multiset-comparator.log"))
try:
    for command, output in commands:
        started = time.time()
        with output.open("w") as stream, (root / "multiset-stderr.log").open("w") as errors:
            done = subprocess.run(command, cwd=root, env=environment, stdout=stream,
                                  stderr=errors, timeout=240)
        report["commands"].append(dict(executable=Path(command[0]).name, arguments=command[1:],
            exit_code=done.returncode, seconds=time.time() - started, output_bytes=output.stat().st_size))
        if done.returncode:
            print((root / "multiset-stderr.log").read_text(errors="replace")[-3000:], flush=True)
            print(output.read_text(errors="replace")[-7000:], flush=True)
            raise SystemExit(done.returncode)
    report["success"] = True
finally:
    report["finished"] = time.time()
    report["memory_peak"] = (cgroup / "memory.peak").read_text().strip()
    (root / "multiset_comparison.json").write_text(json.dumps(report, indent=2) + "\n")
