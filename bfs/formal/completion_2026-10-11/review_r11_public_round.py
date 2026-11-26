"""Close one bounded development card without promoting whole-paper gates."""
from pathlib import Path
import copy
import hashlib
import json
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


lo, hi = map(int, sys.argv[1:])
hp = H / 'PLANNING_HANDOFF.json'
handoff = read(hp)
cp = ROOT / handoff['active_proof_card']
card = read(cp)
current = read(H / 'CURRENT_PUBLIC_SOURCE.json')
assert card['attempt_range'] == [lo, hi] and card['attempts_launched'] == list(range(lo, hi + 1))
assert len(card['deliverables']) == 6 and not card['whole_paper_verified']
rows = []
for n in range(lo, hi + 1):
    out = H / f'R11_public_component_{n}'
    spec, observed = read(out / 'spec.json'), read(out / 'observation.json')
    assert observed['unit']['MainPID'] == '0' and observed['progress']['stage'] in ['complete', 'failed']
    assert sha(out / 'sources.zip') == spec['input_archive_sha256']
    assert sha(out / 'results.zip') == read(out / 'retrieval.json')['sha256']
    with zipfile.ZipFile(out / 'results.zip') as result:
        assert result.testzip() is None and json.loads(result.read('transport.json')) == spec
        if observed['progress']['stage'] == 'complete':
            assert read(out / 'validation.json')['statements'] == spec['statement_count']
            assert json.loads(result.read('component_pass.json'))['statement_count'] == spec['statement_count']
        else:
            assert 'component_pass.json' not in result.namelist()
            assert json.loads(result.read('failure.json')) == observed['failure']
    rows.append(dict(attempt=n, status=observed['progress']['stage'], component=spec['component'],
                     source_sha256=sha(out / 'sources.zip'), results_sha256=sha(out / 'results.zip'),
                     compiled_modules=observed['progress']['compiled_modules'], accepted_proof_credit=0))
entry = card['source_screen_entry_statements']
review = dict(status='reviewed_incomplete', attempt_range=[lo, hi], evidence=rows,
              checked_entry_named_statements=entry, checked_exit_named_statements=current['named_statements'],
              nonadditive_new_statements=current['named_statements'] - entry,
              full_deliverables=card['deliverables'], full_deliverables_closed=0,
              next_range=[hi + 1, hi + 6], goal_continues=True, limits_changed=False,
              full_imported_kernel_invoked=False, new_accepted_proof_credit=0, whole_paper_verified=False)
rp = H / f'R11_public_card_review_{lo}_{hi}.json'
assert not rp.exists()
write(rp, review)
action = ('Compose the checked CPU bank unlink through actual erase stages, owned-input preparation, '
          'control/counter wrappers and enclosing Core/Step/initialized History. Preserve runtime definitions, '
          'theorem interfaces, actual selected charges and all limits. All six full deliverables, '
          'enclosing Core/Step/initialized History, initial bank/input construction, finite stored controller/'
          'code/source ownership, allocation/lifetimes/simultaneous RAM, graph expectation, ordinary BFS, '
          'both manuscripts and final source/kernel/CI/public artifact/referee/Palomar remain. Goal active.')
delivery_path = card.get('working_delivery_card')
if delivery_path:
    delivery = read(ROOT / delivery_path)
    assert delivery['delivery_obligation'] == 'C02.2'
    action = delivery['next_concrete_endpoint']
    assert action and not delivery.get('whole_paper_verified', False)
card.update(status='reviewed_incomplete', bounded_card_review_performed=True, review_file=rp.name,
            review_sha256=sha(rp), next_action=action, latest_attempt_terminal_and_retrieved=True)
write(cp, card)
lp = ROOT / handoff['itemized_native_cost_round_progress']
ledger = read(lp)
ledger.update(attempts_launched=list(range(lo, hi + 1)), immutable_round_snapshot=True,
              round_review=rp.relative_to(ROOT).as_posix(), round_review_sha256=sha(rp),
              incomplete_attempts=[r for r in rows if r['status'] == 'failed'])
write(lp, ledger)
new_card = copy.deepcopy(card)
new_card.update(status='ready', attempt_range=[hi + 1, hi + 6], attempts_launched=[],
                remaining_attempt_identifiers=list(range(hi + 1, hi + 7)), previous_reviewed_card=cp.name,
                bounded_card_review_performed=False, source_screen_entry_statements=current['named_statements'],
                nonadditive_new_source_checked_statements=0, public_module_source_checked_new_statements=0,
                review_file=None, review_sha256=None)
new_card['first_work'] = [action, f'Entry{current["attempt"]}: {current["named_statements"]} named statements; all six full deliverables remain.']
ncp = H / f'R11_public_unlink_RAM_review_{hi + 1}.json'
assert not ncp.exists()
write(ncp, new_card)
new_ledger = copy.deepcopy(ledger)
for key in ['immutable_round_snapshot', 'round_review', 'round_review_sha256', 'latest_incomplete_attempt']:
    new_ledger.pop(key, None)
new_ledger.update(attempt_range=[hi + 1, hi + 6], attempts_launched=[], incomplete_attempts=[],
                  source_screen_entry_statements=current['named_statements'],
                  nonadditive_new_source_screened_statements=0, complete_source_screens_this_round=[],
                  previous_round_review=rp.relative_to(ROOT).as_posix(), previous_round_review_sha256=sha(rp))
new_ledger['public_module_progress']['new_since_round_entry'] = 0
nlp = H / f'R11_NATIVE_COST_ROUND_PROGRESS_{hi + 1}_{hi + 6}.json'
assert not nlp.exists()
write(nlp, new_ledger)
handoff.update(active_proof_card=ncp.relative_to(ROOT).as_posix(), next_action=action,
               itemized_native_cost_round_progress=nlp.relative_to(ROOT).as_posix(), itemized_native_cost_round_progress_sha256=sha(nlp),
               remote_job_terminal_and_progress_fetched=True, no_remote_research_job_expected_at_handoff=True,
               pending_retrieval=False, latest_public_card_review=rp.relative_to(ROOT).as_posix(), latest_public_card_review_sha256=sha(rp))
handoff['public_component_audit'].update(active=False, status='terminal_round_reviewed')
handoff['next_proof_card'].update(path=ncp.relative_to(ROOT).as_posix(), attempt_range=[hi + 1, hi + 6],
                                  attempts_launched=[], remaining_attempt_identifiers=list(range(hi + 1, hi + 7)))
write(hp, handoff)
print(json.dumps(dict(reviewed=[lo, hi], new_checked_statements=current['named_statements'] - entry,
                      next_card=[hi + 1, hi + 6], whole_paper_verified=False)))
