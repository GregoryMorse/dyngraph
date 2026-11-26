"""Preserve incomplete mutation proofs without changing the passing source pin."""
from pathlib import Path
import hashlib
import json
import re
import sys
import zipfile

H = Path(__file__).resolve().parent
ROOT = H.parents[2]
REPORT = H / 'R11_mutation_wip_767.json'
DRAFT = H / 'R11_native_cpu_mutation_drafts_2026-11-04'


def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n', encoding='utf-8')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def evidence():
    rows = []
    for attempt in range(763, 768):
        out = H / f'R11_public_component_{attempt}'
        spec = read(out / 'spec.json')
        observed = read(out / 'observation.json')
        assert observed['unit']['MainPID'] == '0'
        assert observed['progress']['stage'] == 'failed'
        assert observed['result'] is None
        assert spec['toolchain'] == 'leanprover/lean4:v4.35.0-rc3'
        assert spec['component'] == 'mutation'
        assert sha(out / 'sources.zip') == spec['input_archive_sha256']
        assert sha(out / 'results.zip') == read(out / 'retrieval.json')['sha256']
        with zipfile.ZipFile(out / 'sources.zip') as source, zipfile.ZipFile(out / 'results.zip') as result:
            assert source.testzip() is None and result.testzip() is None
            assert json.loads(result.read('transport.json')) == spec
            assert 'component_pass.json' not in result.namelist()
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
            failures = observed['failure']['failures']
            assert len(failures) == 1
            module, failure = next(iter(failures.items()))
            assert failure['exit_code'] == 1 and '(kernel) deep recursion detected' in failure['log']
            assert failure['log'] == result.read('compile_' + module + '.log').decode('utf-8')
            for module in observed['progress']['compiled_modules']:
                assert result.read('compile_' + module + '.log') == b''
        rows.append(dict(attempt=attempt, status='failed', source_sha256=sha(out / 'sources.zip'),
                         results_sha256=sha(out / 'results.zip'),
                         compiled_modules=observed['progress']['compiled_modules'],
                         failures=failures, main_pid=0))
    spec = read(H / 'R11_public_component_767/spec.json')
    return dict(status='incomplete_component_archived', attempt_range=[763, 767], evidence=rows,
                last_complete_source_screen=762, last_complete_named_statements=562,
                last_complete_named_modules=103, candidate_new_statements=17,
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
    current = read(H / 'CURRENT_PUBLIC_SOURCE.json')
    assert (current['attempt'], current['named_statements'], current['named_modules']) == (762, 562, 103)
    current_hash = sha(H / 'CURRENT_PUBLIC_SOURCE.json')
    report = evidence()
    with zipfile.ZipFile(H / 'R11_public_component_767/sources.zip') as archive:
        for module in report['candidate_modules']:
            assert (DRAFT / (module + '.lean')).read_bytes() == archive.read('source/' + module + '.lean')
    write(REPORT, report)
    manifest = read(DRAFT / 'DRAFT_MANIFEST.json')
    compiled = report['evidence'][-1]['compiled_modules']
    failed = report['evidence'][-1]['failures']
    manifest.update(status='incomplete_component_source_check_failed', compiled=False,
                    latest_attempt=767, latest_complete_source_screen=762,
                    literal_type_and_allowed_axiom_checks_completed=False,
                    evidence=REPORT.relative_to(ROOT).as_posix(), evidence_sha256=sha(REPORT))
    for module, row in manifest['modules'].items():
        row.update(compiled=module in compiled,
                   status=('compiled_in_incomplete_component' if module in compiled else
                           'kernel_recursion_failure' if module in failed else 'skipped_dependency_failed'),
                   source_sha256=report['candidate_source_sha256'][module],
                   named_type_and_axiom_metadata_checked=False)
    write(DRAFT / 'DRAFT_MANIFEST.json', manifest)
    action = ('Next attempt768: repair CPUQueryPipeline.correct_cost while preserving frozen runtime definitions, '
              'theorem headers, cost targets and limits. First try generalizing the computed query state with an '
              'explicit equality before applying the checked continuation. Attempt767 is terminal and its exact '
              'sources/results are local; no new proof credit. Then finish original overwrite/insert and BankPut '
              'guards/branches, frame/input observations, enclosing Core/Step/initialized History, finite stored '
              'controller/code/source construction, lifetimes and simultaneous RAM, graph expectation, ordinary '
              'BFS, both manuscripts and final source/kernel/CI/public artifact/referee/Palomar gates. '
              'The full goal remains active; all six full deliverables remain open. No job was launched by this checkpoint.')
    hp = H / 'PLANNING_HANDOFF.json'
    handoff = read(hp)
    cp = ROOT / handoff['active_proof_card']
    card = read(cp)
    assert card['attempts_launched'] == list(range(764, 768))
    assert len(card['deliverables']) == 6 and not card['whole_paper_verified']
    card.update(next_action=action, latest_failed_attempt=767,
                latest_attempt_terminal_and_retrieved=True,
                unfinished_candidate_checkpoint=REPORT.relative_to(ROOT).as_posix(),
                unfinished_candidate_checkpoint_sha256=sha(REPORT))
    card['first_work'][0] = action
    write(cp, card)
    lp = ROOT / handoff['itemized_native_cost_round_progress']
    ledger = read(lp)
    ledger.update(attempts_launched=card['attempts_launched'], latest_incomplete_attempt=767,
                  incomplete_attempts=[r for r in report['evidence'] if r['attempt'] >= 764],
                  unfinished_candidate_checkpoint=REPORT.relative_to(ROOT).as_posix(),
                  unfinished_candidate_checkpoint_sha256=sha(REPORT))
    assert ledger['latest_complete_source_screen'] == 762
    assert ledger['nonadditive_new_source_screened_statements'] == 0
    write(lp, ledger)
    handoff.update(next_action=action, itemized_native_cost_round_progress_sha256=sha(lp),
                   remote_job_terminal_and_progress_fetched=True,
                   no_remote_research_job_expected_at_handoff=True, pending_retrieval=False,
                   unfinished_mutation_checkpoint=REPORT.relative_to(ROOT).as_posix(),
                   unfinished_mutation_checkpoint_sha256=sha(REPORT))
    handoff['public_component_audit'].update(active=False, status='failed767_terminal_results_retrieved')
    write(hp, handoff)
    path = H / 'R11_NATIVE_PUT_HANDOFF.md'
    text = path.read_text(encoding='utf-8')
    i = text.index('## Exact next backend action')
    path.write_text(text[:i] + '## Exact next backend action\n\n' + action + '\n\n'
                    'Work-in-progress details: [R11_MUTATION_WIP_767.md](R11_MUTATION_WIP_767.md).\n', encoding='utf-8')
    assert sha(H / 'CURRENT_PUBLIC_SOURCE.json') == current_hash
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
    print(json.dumps(dict(status='passed_incomplete_evidence_checkpoint', last_complete_attempt=762,
                          latest_failed_attempt=767, new_proof_credit=0, whole_paper_verified=False)))
