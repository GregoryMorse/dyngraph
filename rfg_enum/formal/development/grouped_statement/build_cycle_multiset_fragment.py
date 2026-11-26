"""Build the literal multiset bridge interface from kernel-reported dependencies.

This is a supporting compaction interface, not a whole-paper release. Theorem
proofs become Challenge holes. Two proof-bearing constructors are abstracted
with complete data-field equations (and extensional finite-support uniqueness);
all other computational bodies remain literal.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.machinery
import importlib.util
import json
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--formal", type=Path, required=True)
args = parser.parse_args()
formal = args.formal.resolve()
root = Path(__file__).resolve().parent
report_path = root / "multisets/STATEMENT_DEPENDENCIES.json"
report = json.loads(report_path.read_text(encoding="utf-8"))
loader = importlib.machinery.SourceFileLoader(
    "multiset_port_syntax", str(formal / "evidence/migration/prepare_port.py.txt")
)
spec = importlib.util.spec_from_loader(loader.name, loader)
syntax = importlib.util.module_from_spec(spec)
loader.exec_module(syntax)
pattern = re.compile(
    r"(?m)^(?:@\[[^\n]*\]\s+)?(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(theorem|def|abbrev|structure|inductive|class)\s+([^\s(:{]+)"
)


def declarations(text):
    masked = syntax.masked(text)
    starts = list(pattern.finditer(masked))
    result = {}
    for index, hit in enumerate(starts):
        end = starts[index + 1].start() if index + 1 < len(starts) else len(text)
        scope = re.search(
            r"(?m)^(?:end(?:\s+[\w.]+)?|section(?:\s+[\w.]+)?|variable\b.*|"
            r"universe\b.*|namespace\b.*|open\b.*|#print\b.*|set_option\b.*|attribute\b.*)\s*$",
            masked[hit.end():end],
        )
        if scope:
            end = hit.end() + scope.start()
        value = text[hit.start():end].rstrip() + "\n"
        value = re.sub(r"\n[ \t]*/-(?:(?!-/).)*-/[ \t\r\n]*$", "\n", value, flags=re.S)
        preceding = text[starts[index - 1].end() if index else 0:hit.start()]
        doc = re.search(r"/--(?:(?!-/).)*-/\s*$", preceding, flags=re.S)
        if hit[1] == "theorem":
            assignment = re.search(r"\s:=\s", syntax.masked(value))
            assert assignment, hit[2]
            value = value[:assignment.start()] + " := by sorry\n"
        result[hit[2]] = dict(kind=hit[1], text=(doc[0].strip() + "\n" if doc else "") + value)
    return result


inputs = {
    report_path.relative_to(root).as_posix(): hashlib.sha256(report_path.read_bytes()).hexdigest(),
    Path(__file__).name: hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
parsed, selected, keys = {}, {}, {}
for row in report["declarations"]:
    prefix = next(p for p in ("ReducibleFlow.Formal.", "ReducibleFlow.Statement.")
                  if row["name"].startswith(p))
    module = row["source_module"]
    if module not in parsed:
        relative = Path(module.replace(".", "/") + ".lean")
        path = root / relative
        if not path.is_file():
            path = formal / relative
        inputs[path.relative_to(formal).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
        parsed[module] = declarations(path.read_text(encoding="utf-8"))
    tail = row["name"].removeprefix(prefix)
    while tail not in parsed[module] and "." in tail:
        tail = tail.rsplit(".", 1)[0]
    assert tail in parsed[module], (row["name"], module)
    key = prefix + tail
    selected[key] = parsed[module][tail]
    keys[row["name"]] = key

dependencies = {name: set() for name in selected}
for row in report["declarations"]:
    key = keys[row["name"]]
    dependencies[key].update(keys[d] for d in row["dependencies"] if d in keys)
    dependencies[key].discard(key)
for key, row in selected.items():
    tokens = set(re.findall(r"[\w.]+", syntax.masked(row["text"])))
    namespace = key.rsplit(".", 1)[0]
    dependencies[key].update(other for other, value in selected.items()
        if other != key and value["kind"] == "theorem"
        and other.rsplit(".", 1)[0] == namespace and other.rsplit(".", 1)[1] in tokens)

chunks = [
    "module\npublic import Mathlib.Data.Finsupp.Multiset\n"
    "public import Mathlib.Data.Multiset.Powerset\npublic import Mathlib.Data.PNat.Basic\n"
    "public import Mathlib.Algebra.Order.BigOperators.Group.Multiset\n"
    "public import Mathlib.SetTheory.Cardinal.Finite\npublic import Mathlib.Data.Nat.Choose.Sum\n\n",
    "/-! Supporting multiset compaction interface. Not the combined whole-paper statement. -/\n",
    "@[expose] public section\nnoncomputable section\n",
]
emitted = set()
for namespace in ("Formal", "Statement"):
    if namespace == "Formal":
        chunks.append("section NativeArithmeticInstances\n"
                      "attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat\n")
    chunks.append(f"namespace ReducibleFlow.{namespace}\nuniverse u v w\n")
    if namespace == "Formal":
        chunks.append("variable {V : Type u}\nopen Classical\n")
    else:
        chunks.append("open ReducibleFlow.Formal\nopen scoped BigOperators\n")
    pending = [name for name in selected if name.startswith(f"ReducibleFlow.{namespace}.")]
    while any(name not in emitted for name in pending):
        ready = [name for name in pending if name not in emitted and dependencies[name] <= emitted]
        assert ready, {name: sorted(dependencies[name] - emitted)
                       for name in pending if name not in emitted}
        name = ready[0]
        value = selected[name]["text"]
        if name in ("ReducibleFlow.Statement.numericCycleFinsupp",
                    "ReducibleFlow.Statement.multisetNumericProfile"):
            # Fully determined representation constructors, not count oracles.
            # Their complete data-field equations are compared below. This
            # avoids matching elaborator-generated support
            # proof names between distinct compilation environments.
            assignment = re.search(r"\s:=\s", syntax.masked(value))
            assert assignment
            where = re.search(r"\swhere\s", syntax.masked(value))
            start = min(assignment.start(), where.start()) if where else assignment.start()
            value = value[:start] + " := by sorry\n"
        chunks.append(value + "\n")
        if name.endswith((".cycle_inventory_finite", ".cycle_partition_finite")):
            chunks.append(f"attribute [local instance] {name.rsplit('.', 1)[1]}\n\n")
        emitted.add(name)
    chunks.append(f"end ReducibleFlow.{namespace}\n\n")
    if namespace == "Formal":
        chunks.append("end NativeArithmeticInstances\n\n")

out = root / "multisets"
claim = "".join(chunks).rstrip() + "\n"
(out / "MultisetChallenge.lean").write_bytes(claim.encode())
(out / "MultisetSolution.lean").write_bytes(b"module\npublic import CycleMultisetArithmetic\n")
targets = sorted(name for name, row in selected.items() if row["kind"] == "theorem")
config = dict(challenge_module="MultisetChallenge", solution_module="MultisetSolution",
    theorem_names=targets, definition_names=["ReducibleFlow.Statement.numericCycleFinsupp",
        "ReducibleFlow.Statement.multisetNumericProfile"],
    permitted_axioms=["propext", "Quot.sound", "Classical.choice"])
constraints = {"ReducibleFlow.Statement.numericCycleFinsupp": [
    "ReducibleFlow.Statement.numeric_cycle_finsupp_values",
    "ReducibleFlow.Statement.numeric_cycle_finsupp_unique"],
    "ReducibleFlow.Statement.multisetNumericProfile": [
        "ReducibleFlow.Statement.multiset_numeric_profile_fields"]}
assert all(item in targets for values in constraints.values() for item in values)
(out / "CONSTRAINED_IMPLEMENTATIONS.json").write_bytes((json.dumps(constraints, indent=2) + "\n").encode())
(out / "comparator.json").write_bytes((json.dumps(config, indent=2) + "\n").encode())
summary = dict(whole_paper_complete=False, lines=len(claim.splitlines()), bytes=len(claim.encode()),
    sha256=hashlib.sha256(claim.encode()).hexdigest(), theorem_targets=len(targets),
    unconstrained_computational_definition_holes=0, fully_constrained_constructors=2,
    inputs=inputs, declarations=sorted(selected))
(out / "BUILD_REPORT.json").write_bytes((json.dumps(summary, indent=2) + "\n").encode())
print(json.dumps({key: value for key, value in summary.items()
                  if key not in ("inputs", "declarations")}, indent=2))
assert summary["lines"] <= 1000 and summary["bytes"] <= 102400
