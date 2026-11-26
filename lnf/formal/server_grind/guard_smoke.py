"""Exercise protected-source and correction-provenance rejection paths."""
import json
from pathlib import Path
import sys

job = Path("/home/morse/codex-lnf-formal-20261006-source-repair-trace")
sys.path.insert(0, str(job / "control"))
from controller import digest, guard_revision

dest = job / "control/guard-smoke"
(dest / "lnf/formal").mkdir(parents=True, exist_ok=True)
frozen, original = dest / "protected.py", dest / "paper.tex"
frozen.write_text("protected baseline")
original.write_text("original claim")
baseline = {"frozen_sha256": {frozen.name: digest(frozen)},
            "original_inputs_sha256": {original.name: digest(original)}}
assert guard_revision(dest, baseline) == []
frozen.write_text("weakened checker")
try:
    guard_revision(dest, baseline)
except RuntimeError as error:
    assert "Protected" in str(error)
else:
    raise AssertionError("Checker modification was admitted")
frozen.write_text("protected baseline")
original.write_text("corrected claim")
manifest = dest / "lnf/formal/CORRECTIONS.json"
manifest.unlink(missing_ok=True)
try:
    guard_revision(dest, baseline)
except FileNotFoundError:
    pass
else:
    raise AssertionError("Unrecorded paper correction was admitted")
manifest.write_text(json.dumps({"revisions": [{"path": original.name,
    "original_sha256": baseline["original_inputs_sha256"][original.name],
    "current_sha256": digest(original), "reason": "explicit witness and replacement",
    "claim_ids": ["fixture:claim"], "proof_roots": ["Fixture.corrected"]}]}))
assert guard_revision(dest, baseline, {"audited_roots": {"Fixture.corrected": []}}) == [original.name]
try:
    guard_revision(dest, baseline, {"audited_roots": {}})
except RuntimeError as error:
    assert "audited" in str(error)
else:
    raise AssertionError("Unaudited correction was admitted")
result = {"protected_checker_rejected": True, "unrecorded_correction_rejected": True,
          "correction_without_audited_root_rejected": True, "explicit_audited_correction_accepted": True}
(job / "control/guard_smoke_result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result))
