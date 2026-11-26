"""Record the rejected size experiment, without relabeling it as evidence."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
DIRECTORY = ROOT / 'let_elections'
source = DIRECTORY / 'LetElectionChallenge.lean'
report = dict(raw_Lean_report=False, diagnostic_summary_only=True,
    publication_candidate_accepted=False, step2_complete=False,
    mathematical_proof_failure_established=False,
    source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
    lines=len(source.read_bytes().splitlines()), bytes=source.stat().st_size,
    builder_sha256=hashlib.sha256((ROOT / 'build_let_elections.py').read_bytes()).hexdigest(),
    parser_only_test='An earlier explicit-delimiter variant returned PARSER_OK '
        'under canonical Lean/Mathlib notation imports; this is not a passing '
        'current-source elaboration or proof receipt.',
    elaboration_test=dict(host='157.181.172.78',
        unit='enum-let-explicit-proposition-20261106-01',
        observed_systemd_result='oom-kill', observed_main_status=15,
        requested_memory_max_bytes=2000 * 1024**2, requested_swap_max_bytes=0,
        observed_memory_peak_bytes=None,
        reason_no_peak='The cgroup killed the job before its Python receipt could finalize.'),
    prior_capped_trials_also_failed=True,
    final_family_corollaries_not_added=True,
    generated_diagnostic_sources_retained_locally=False,
    reproducible_from_builder=True,
    interpretation='Reject this combined local-legend candidate. Do not replace the '
        'passing entries, raise resource caps, promote coverage or claim official acceptance.')
(ROOT / 'LET_ELECTION_DIAGNOSTIC.json').write_bytes((json.dumps(report, indent=2) + '\n').encode())
print(json.dumps(report, indent=2))
