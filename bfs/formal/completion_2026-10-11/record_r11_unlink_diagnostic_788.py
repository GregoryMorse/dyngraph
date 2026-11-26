"""Record exact diagnostic evidence with no paper-proof promotion."""
from pathlib import Path
import hashlib
import json
import re
import sys
import zipfile

H = Path(__file__).resolve().parent
ROOT = H.parents[2]
sys.path.insert(0, str(ROOT / 'bfs/formal'))
from resource_limits import require_memory_budget
require_memory_budget()


def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n', encoding='utf-8')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate():
    out = H / 'R11_public_component_788'
    spec = read(out / 'spec.json')
    observed = read(out / 'observation.json')
    assert spec['component'] == 'unlink_diagnostic' and spec['diagnostic_only'] and not spec['promotable']
    assert spec['new_paper_proof_credit'] == 0 and spec['new_statements'] == 17
    assert observed['unit']['MainPID'] == '0' and observed['progress']['stage'] == 'failed'
    assert sha(out / 'sources.zip') == spec['input_archive_sha256']
    assert sha(out / 'results.zip') == read(out / 'retrieval.json')['sha256']
    module = 'WordHashCommonBackendCPUUnlinkAdvanceDiagnostic'
    folder = H / 'R11_unlink_transfer_diagnostic_2026-11-04'
    review = read(folder / 'REVIEW.json')
    with zipfile.ZipFile(H / 'R11_public_component_787/sources.zip') as original, zipfile.ZipFile(out / 'sources.zip') as source, zipfile.ZipFile(out / 'results.zip') as result:
        assert source.testzip() is None and result.testzip() is None
        assert json.loads(result.read('transport.json')) == spec
        text = source.read('source/' + module + '.lean').decode('utf-8')
        assert text.encode('utf-8') == result.read('source/' + module + '.lean')
        assert hashlib.sha256(text.encode('utf-8')).hexdigest() == spec['source_sha256'][module]
        prefix = original.read('source/WordHashCommonBackendCPUUnlinkAdvance.lean').decode('utf-8').split('theorem correct_cost ', 1)[0]
        assert hashlib.sha256(prefix.encode('utf-8')).hexdigest() == review['original_prefix_sha256']
        assert text.startswith(prefix.replace('namespace DynamicLexBFS.WordHashCommonBackendCPUUnlinkAdvance',
                                              'namespace DynamicLexBFS.' + module))
        log = result.read('compile_' + module + '.log').decode('utf-8')
        assert observed['failure']['failures'][module]['log'] == log[-12000:]
        diagnostics = [line for line in log.splitlines() if 'error:' in line or 'warning:' in line]
        assert len(diagnostics) == 1 and '(kernel) deep recursion detected' in diagnostics[0]
        match = re.match(re.escape(module) + r'\.lean:(\d+):\d+: error:', diagnostics[0])
        assert match
        line = int(match[1])
        markers = [(i, value.split(': ', 1)[1]) for i, value in enumerate(text.splitlines(), 1)
                   if value.startswith('-- Diagnostic probe: ')]
        assert [label for _, label in markers] == review['probes']
        probes = []
        for index, (start, label) in enumerate(markers):
            end = markers[index + 1][0] - 1 if index + 1 < len(markers) else len(text.splitlines())
            probes.append(dict(probe=label, first_line=start, last_line=end,
                               status='kernel_recursion_reported' if start <= line <= end else 'no_compiler_error_reported'))
        assert [p['probe'] for p in probes if p['status'] == 'kernel_recursion_reported'] == ['cost_projection_from_checked_profile']
    report = dict(status='diagnostic_only_failure_isolated_to_scalar_cost_projection', check=788,
                  source_archive_sha256=sha(out / 'sources.zip'), results_archive_sha256=sha(out / 'results.zip'),
                  source_module=module, source_sha256=spec['source_sha256'][module],
                  log_sha256=hashlib.sha256(log.encode('utf-8')).hexdigest(), diagnostics=diagnostics, probes=probes,
                  interpretation='Exact statement-type identity and memory projection report no errors;the scalar projection from the checked costed profile reports kernel recursion. This narrows proof conversion and is not a proof of the original full theorem.',
                  original_candidate_and_all_paper_audit_roots_preserved=True,
                  attempted_next_repair='Abstract the conjunction-cost extractor before specialization,then compose the unchanged full theorem with the checked memory equality.',
                  new_paper_proof_credit=0, promotable=False, full_imported_kernel_invoked=False,
                  whole_paper_verified=False, limits_changed=False)
    return report


rp = H / 'R11_unlink_diagnostic_788.json'
if sys.argv[1:] == ['--record']:
    assert not rp.exists()
    recorded = validate()
    write(rp, recorded)
    hp = H / 'PLANNING_HANDOFF.json'
    handoff = read(hp)
    lp = ROOT / handoff['itemized_native_cost_round_progress']
    ledger = read(lp)
    card = read(ROOT / handoff['active_proof_card'])
    assert card['attempt_range'] == [788, 793] and card['attempts_launched'] == [788, 789]
    ledger.update(attempts_launched=card['attempts_launched'],
                  diagnostic_evidence=dict(path=rp.relative_to(ROOT).as_posix(), sha256=sha(rp)),
                  incomplete_attempts=[dict(attempt=788, status='failed_diagnostic_only',
                                            source_sha256=recorded['source_archive_sha256'],
                                            results_sha256=recorded['results_archive_sha256'], paper_proof_credit=0)])
    write(lp, ledger)
    handoff.update(itemized_native_cost_round_progress_sha256=sha(lp), unlink_transfer_diagnostic=ledger['diagnostic_evidence'])
    write(hp, handoff)
else:
    assert not sys.argv[1:] and read(rp) == validate()
print(json.dumps(dict(status='diagnostic_evidence_validated', failed_probe='cost_projection_from_checked_profile',
                      new_paper_proof_credit=0, promotable=False)))
