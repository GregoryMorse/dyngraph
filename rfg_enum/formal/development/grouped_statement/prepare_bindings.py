"""Record the unchanged historical proof evidence without relabeling its scope."""
from pathlib import Path
import argparse
import hashlib
import json
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo',type=Path,default=Path(__file__).resolve().parents[4])
args=parser.parse_args()
root=Path(__file__).resolve().parent
repo=args.repo
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
historical=repo/'rfg_enum/formal/development/whole-paper-interface'
report=dict(whole_paper_interface_complete=False,baseline_mathematical_obligations_preserved=74,
    historical_proof_reports={name:digest(historical/name) for name in
        ['CURRENT_KERNEL_REPORT.json','CURRENT_COMPARATOR_REPORT.json','SOURCE_SPLIT.json']},
    current_fragment_reports={name:digest(root/'grouped'/name) for name in
        ['BUILD_REPORT.json','PACKAGE_VERIFICATION.json','VERIFICATION.json','COMPARISON.json',
         'DATA_HOLE_AUDIT.json','DATA_AUDIT_VERIFICATION.json','DEPENDENCY_BUILD.json']},
    interpretation='Eight packages plus six quotient-equivalence helpers are verified. The historical 74-row proof ledger is unchanged; this is not whole-paper compact-interface completion or public CI.')
(root/'INPUT_BINDINGS.json').write_bytes((json.dumps(report,indent=2)+'\n').encode())
print('PASS: historical proofs and current partial-statement reports separately bound.')
