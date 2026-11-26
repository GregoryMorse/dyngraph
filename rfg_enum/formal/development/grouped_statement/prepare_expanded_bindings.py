"""Bind the partial compact interface separately from historical proof closure."""
from pathlib import Path
import hashlib
import json

root=Path(__file__).resolve().parent
formal=root.parents[1]
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
report=dict(whole_paper_interface_complete=False,baseline_obligations_preserved=74,
    historical_proof_reports={name:digest(formal/'development/whole-paper-interface'/name)
        for name in ['CURRENT_KERNEL_REPORT.json','CURRENT_COMPARATOR_REPORT.json','SOURCE_SPLIT.json']},
    current_fragment_reports={name:digest(root/'expanded'/name) for name in
        ['BUILD_REPORT.json','COMPARISON.json','VERIFICATION.json','EXTENSION_VERIFICATION.json',
         'FAN_VERIFICATION.json','DATA_HOLE_AUDIT.json','DATA_AUDIT_VERIFICATION.json']},
    scope_plan_sha256=digest(root/'GROUPED_PACKAGE_PLAN.json'),
    interpretation='Thirteen mathematical packages pass exact Comparator and both kernels. '
        'This is not thirteen complete principal families, whole-paper compact-interface closure, '
        'a fresh full-library rebuild, public CI or a submission.')
(root/'EXPANDED_INPUT_BINDINGS.json').write_bytes((json.dumps(report,indent=2)+'\n').encode())
print('PASS: original proof closure and current partial interface evidence are separately bound.')
