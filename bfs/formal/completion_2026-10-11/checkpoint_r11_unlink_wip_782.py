"""Archive the incomplete unlink candidate without promoting its source pin."""
from pathlib import Path
import hashlib
import json
import re
import sys
import zipfile

H = Path(__file__).resolve().parent
ROOT = H.parents[2]
REPORT = H / 'R11_unlink_wip_782.json'
DRAFT = H / 'R11_native_cpu_unlink_drafts_2026-11-04'


def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n', encoding='utf-8')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def evidence():
    rows = []
    for attempt in range(779, 783):
        out = H / f'R11_public_component_{attempt}'
        spec = read(out / 'spec.json')
        observed = read(out / 'observation.json')
        assert observed['unit']['MainPID'] == '0'
        assert observed['progress']['stage'] == 'failed' and observed['result'] is None
        assert observed['unit']['MemoryMax'] == '8000000000'
        assert observed['unit']['MemorySwapMax'] == '0'
        assert spec['toolchain'] == 'leanprover/lean4:v4.35.0-rc3'
        assert spec['component'] == 'unlink_round' and spec['new_statements'] == 20
        assert sha(out / 'sources.zip') == spec['input_archive_sha256']
        assert sha(out / 'results.zip') == read(out / 'retrieval.json')['sha256']
        with zipfile.ZipFile(out / 'sources.zip') as source, zipfile.ZipFile(out / 'results.zip') as result:
            assert source.testzip() is None and result.testzip() is None
            assert json.loads(result.read('transport.json')) == spec
            assert 'component_pass.json' not in result.namelist()
            assert json.loads(result.read('failure.json')) == observed['failure']
            for module in spec['new_modules']:
                name = 'source/' + module + '.lean'
                data = source.read(name)
                assert data == result.read(name)
                assert hashlib.sha256(data).hexdigest() == spec['source_sha256'][module]
                text = data.decode('utf-8')
                assert text.startswith('module\n') and '@[expose] public section' in text
                assert len(text.splitlines()) <= 10000
                assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|elab|macro|syntax|implemented_by|extern)\b|debug\.', text)
                assert not re.search(r'set_option\s+(maxRecDepth|maxHeartbeats|maxMemory)', text)
            failures = []
            for module, failure in observed['failure']['failures'].items():
                log = result.read('compile_' + module + '.log').decode('utf-8')
                assert failure['exit_code'] == 1 and failure['log'] == log[-12000:]
                failures.append(dict(module=module, exit_code=1,
                                     log_sha256=hashlib.sha256(log.encode('utf-8')).hexdigest(),
                                     diagnostics=[line for line in log.splitlines() if 'error:' in line or 'warning:' in line]))
            assert failures
            for module in observed['progress']['compiled_modules']:
                assert result.read('compile_' + module + '.log') == b''
        rows.append(dict(attempt=attempt, status='failed', source_sha256=sha(out / 'sources.zip'),
                         results_sha256=sha(out / 'results.zip'),
                         compiled_modules=observed['progress']['compiled_modules'],
                         failures=failures, main_pid=0))
    spec = read(H / 'R11_public_component_782/spec.json')
    return dict(status='incomplete_component_archived', attempt_range=[779, 782], evidence=rows,
                last_complete_source_screen=778, last_complete_named_statements=631,
                last_complete_named_modules=119, candidate_new_statements=20,
                candidate_modules=spec['new_modules'],
                candidate_source_sha256={m: spec['source_sha256'][m] for m in spec['new_modules']},
                toolchain=spec['toolchain'], complete_component_passed=False,
                literal_type_and_allowed_axiom_checks_completed=False,
                full_imported_kernel_invoked=False, new_accepted_proof_credit=0,
                whole_paper_verified=False, limits_changed=False)


def validate():
    recorded = read(REPORT)
    assert recorded == evidence()
    return recorded


def record():
    current_path = H / 'CURRENT_PUBLIC_SOURCE.json'
    current = read(current_path)
    assert (current['attempt'], current['named_statements'], current['named_modules']) == (778, 631, 119)
    current_hash = sha(current_path)
    report = evidence()
    with zipfile.ZipFile(H / 'R11_public_component_782/sources.zip') as archive:
        for module in report['candidate_modules']:
            assert (DRAFT / (module + '.lean')).read_bytes() == archive.read('source/' + module + '.lean')
    write(REPORT, report)
    manifest = read(DRAFT / 'DRAFT_MANIFEST.json')
    compiled = report['evidence'][-1]['compiled_modules']
    failed = {row['module'] for row in report['evidence'][-1]['failures']}
    manifest.update(status='incomplete_component_source_check_failed', compiled=False,
                    latest_attempt=782, latest_complete_source_screen=778,
                    literal_type_and_allowed_axiom_checks_completed=False,
                    evidence=REPORT.relative_to(ROOT).as_posix(), evidence_sha256=sha(REPORT))
    for module, row in manifest['modules'].items():
        row.update(compiled=module in compiled,
                   status=('compiled_in_incomplete_component' if module in compiled else
                           'source_check_failed' if module in failed else 'skipped_dependency_failed'),
                   source_sha256=report['candidate_source_sha256'][module],
                   named_type_and_axiom_metadata_checked=False)
    write(DRAFT / 'DRAFT_MANIFEST.json', manifest)
    action = ('Next attempt783: inspect the full archived compile_WordHashCommonBackendCPUUnlinkAdvance.log '
              'from attempt782, repair erasure branch normalization and the correct_cost kernel recursion '
              'without changing frozen779 runtime definitions, theorem headers, cost targets or limits. '
              'Leaves and FlowRefinement compile in the incomplete component; Advance fails and Round '
              'is skipped. No complete source/type/axiom pass or new proof credit. Then finish the actual '
              'unlink round and RAM fuel decrease, depth increment/descent, resume/unwind, original root/'
              'preparation prefix and pop/head/write suffix, and complete PhysicalBank.unlink. All six '
              'full deliverables remain open: enclosing Core/Step/initialized History, initial bank/input '
              'construction, finite stored controller/code/source construction, allocation/lifetimes and '
              'simultaneous RAM, graph expected time, ordinary BFS, both manuscripts and final source/'
              'kernel/CI/public artifact/referee/Palomar gates. Goal active. This housekeeping checkpoint '
              'launched no new research job; attempt782 is terminal and exact evidence is local.')
    hp = H / 'PLANNING_HANDOFF.json'
    handoff = read(hp)
    cp = ROOT / handoff['active_proof_card']
    card = read(cp)
    assert card['attempt_range'] == [782, 787] and card['attempts_launched'] == [782]
    assert len(card['deliverables']) == 6 and not card['whole_paper_verified']
    card.update(next_action=action, latest_failed_attempt=782,
                latest_attempt_terminal_and_retrieved=True,
                unfinished_candidate_checkpoint=REPORT.relative_to(ROOT).as_posix(),
                unfinished_candidate_checkpoint_sha256=sha(REPORT))
    card['first_work'][0] = action
    write(cp, card)
    lp = ROOT / handoff['itemized_native_cost_round_progress']
    ledger = read(lp)
    ledger.update(attempts_launched=[782], latest_incomplete_attempt=782,
                  incomplete_attempts=[report['evidence'][-1]],
                  unfinished_candidate_checkpoint=REPORT.relative_to(ROOT).as_posix(),
                  unfinished_candidate_checkpoint_sha256=sha(REPORT))
    assert ledger['latest_complete_source_screen'] == 778
    assert ledger['nonadditive_new_source_screened_statements'] == 0
    write(lp, ledger)
    handoff.update(next_action=action, itemized_native_cost_round_progress_sha256=sha(lp),
                   remote_job_terminal_and_progress_fetched=True,
                   no_remote_research_job_expected_at_handoff=True, pending_retrieval=False,
                   unfinished_unlink_checkpoint=REPORT.relative_to(ROOT).as_posix(),
                   unfinished_unlink_checkpoint_sha256=sha(REPORT))
    handoff['public_component_audit'].update(active=False, status='failed782_terminal_results_retrieved')
    write(hp, handoff)
    path = H / 'R11_NATIVE_PUT_HANDOFF.md'
    text = path.read_text(encoding='utf-8')
    i = text.index('## Exact next backend action')
    path.write_text(text[:i] + '## Exact next backend action\n\n' + action + '\n\n'
                    'Work-in-progress details: [R11_UNLINK_WIP_782.md](R11_UNLINK_WIP_782.md).\n', encoding='utf-8')
    assert sha(current_path) == current_hash
    validate()


if __name__ == '__main__':
    sys.path.insert(0, str(ROOT / 'bfs/formal'))
    from resource_limits import require_memory_budget
    require_memory_budget()
    if sys.argv[1:] == ['--record']:
        record()
    else:
        assert not sys.argv[1:]
        validate()
    print(json.dumps(dict(status='passed_incomplete_evidence_checkpoint', last_complete_attempt=778,
                          latest_failed_attempt=782, new_proof_credit=0, whole_paper_verified=False)))
