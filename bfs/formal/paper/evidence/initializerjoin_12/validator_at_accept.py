"""Freeze/check a claim-linked mathematical pseudocode component.

The existing remote_audit runner and unchanged request-v2 driver perform Lean
compilation, exact types/axioms and fresh imported-kernel replay. This script
never substitutes metadata checks for those stages.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from resource_limits import require_memory_budget
from round_hygiene import declarations, compare_declarations, check_reviewed_attempt

NEW, CARD, PREFIX, TASK, CLAIMS, CONFIG = [], '', '', '', [], {}
PROFILE = None
sha = lambda data: hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n', encoding='utf-8', newline='\n')


def check_initializer_target(profile):
    """Preserve the pre-helper algorithm and literal full initializer target."""
    pin=profile.get('prehelper_initializer_contract')
    if pin is None:
        return
    assert profile['card']=='initializerjoin' and profile['prefix']=='INITIALIZER_JOIN'
    path=ROOT/pin['path']
    assert path==HERE/'INITIALIZER_JOIN_TARGETS.json' and sha(path.read_bytes())==pin['sha256']
    target=read(path)
    assert target['frozen_before_new_join_supporting_modules']
    original=HERE/'evidence/initializerjoin_00/PaperInitializerMean.lean'
    assert sha(original.read_bytes())==target['algorithm_source_sha256']
    current=declarations((ROOT/target['source']).read_bytes())
    before=declarations(original.read_bytes())
    assert set(before)=={'Output','boundary','root','cache','execute'}
    assert all(current.get(name)==value for name,value in before.items())
    assert current['correct_mean']==('theorem',target['target_header'].rstrip())
    contract=ROOT/target['full_package_contract']
    assert contract==HERE/'INITIALIZER_COMPOSITION_TARGETS.json'
    assert sha(contract.read_bytes())==pin['full_package_contract_sha256']


def verify_accepted_record(path):
    """Read-only source/type/axiom/kernel validation for a ledger component."""
    path = Path(path).resolve()
    assert path.is_relative_to(HERE)
    record = read(path)
    assert record['status'] == 'accepted_mathematical_pseudocode_component'
    assert not record['full_expected_runtime_proved'] and not record['whole_paper_verified']
    profile_path = ROOT / record['profile']
    assert sha(profile_path.read_bytes()) == record['profile_sha256']
    profile = read(profile_path)
    assert profile['card'] == record['card']
    check_initializer_target(profile)
    if profile.get('prehelper_initializer_contract'):
        assert record['complete_initializer_proved'] and not record['complete_initialized_history_proved']
        assert record['prehelper_initializer_contract']==profile['prehelper_initializer_contract']
    if profile.get('required_algorithm_layout_repairs'):
        repairs=profile['required_algorithm_layout_repairs']
        assert record['required_algorithm_layout_repairs']==repairs
        assert record['frozen_target_text_bytes_unchanged'] is False
        assert record['original_algorithm_text_bytes_unchanged'] is False and record['original_algorithm_tokens_preserved']
        assert record['required_algorithm_layout_repair_sha256']=={name:sha((HERE/name).read_bytes()) for name in repairs}
    if profile.get('required_namespace_qualification_repairs'):
        repairs=profile['required_namespace_qualification_repairs']
        assert record['required_namespace_qualification_repairs']==repairs
        assert record['frozen_target_text_bytes_unchanged'] is False
        assert record['required_namespace_qualification_repair_sha256']=={name:sha((HERE/name).read_bytes()) for name in repairs}
    if profile.get('required_implicit_parameter_repairs'):
        repairs=profile['required_implicit_parameter_repairs']
        assert record['required_implicit_parameter_repairs']==repairs
        assert record['frozen_target_text_bytes_unchanged'] is False
        assert record['required_implicit_parameter_repair_sha256']=={name:sha((HERE/name).read_bytes()) for name in repairs}
    check_reviewed_attempt(profile['card'],record['attempt'])
    if record['attempt']>6:
        assert sha((HERE/(profile['prefix']+'_STRATEGY_REVIEW.json')).read_bytes())==record['strategy_review_sha256']
    assert re.fullmatch('[A-Z_]+', profile['prefix'])
    result_path, sources_path = ROOT / record['result_path'], ROOT / record['sources_path']
    assert sha(result_path.read_bytes()) == record['result_sha256']
    assert sha(sources_path.read_bytes()) == record['sources_sha256']
    result, frozen = read(result_path), read(sources_path)
    assert result['status'] == 'passed_source_bound_types_axioms_imported_kernel'
    assert result['toolchain'] == 'leanprover/lean4:v4.35.0-rc3'
    assert result['driver_sha256'] == '23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
    assert result['source_sha256'] == {m: e['sha256'] for m, e in frozen['sources'].items()}
    assert result['modules'] == frozen['dependency_order']
    assert result['theorem_names'] == [n for m in result['modules'] for n in frozen['theorem_names'][m]]
    assert record['new_theorems'] == [n for m in profile['new_modules'] for n in frozen['theorem_names'][m]]
    assert record['new_declarations'] == len(record['new_theorems'])
    assert record['paper_claim_ids'] == profile['paper_claim_ids']
    assert record['obligation_ids'] == profile['obligation_ids']
    for entry in frozen['sources'].values():
        data = (HERE / entry['path']).read_bytes()
        assert sha(data) == entry['sha256'] and len(data.splitlines()) <= 10000
    contract_path = HERE / (profile['prefix'] + '_FROZEN.json')
    assert sha(contract_path.read_bytes()) == record['algorithm_and_statement_freeze_sha256']
    targets = {m: declarations((HERE / frozen['sources'][m]['path']).read_bytes()) for m in profile['new_modules']}
    originals=read(contract_path)['algorithm_and_theorem_targets']
    for module in profile['new_modules']:
        compare_declarations(profile,module,{k:tuple(v) for k,v in originals[module].items()},targets[module])
    assert result['kernel']['fresh'] and result['kernel']['includes_imports'] and result['kernel']['status'] == 'passed'
    for filename, field in [('PaperTypes.log', 'type_log_sha256'), ('PaperAxioms.log', 'axiom_log_sha256')]:
        assert sha(result_path.with_name(filename).read_bytes()) == result[field]
    assert sha(result_path.with_name('kernel.log').read_bytes()) == result['kernel']['log_sha256']
    assert set(result['axioms']) == set(result['theorem_names'])
    assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in result['axioms'].values())
    assert result['resource_properties']['MemorySwapMax'] == '0'
    assert 0 < int(result['resource_properties']['MemoryMax']) <= 8000000000
    return record


def prepare(attempt):
    check_initializer_target(CONFIG)
    prior = read(HERE / 'evidence/wordclients_06/sources.json')
    accepted = read(HERE / 'evidence/wordclients_06/result.json')
    assert accepted['status'] == 'passed_source_bound_types_axioms_imported_kernel'
    assert accepted['kernel']['fresh'] and accepted['kernel']['includes_imports']
    assert accepted['source_sha256'] == {m: e['sha256'] for m, e in prior['sources'].items()}
    for dependency in CONFIG.get('supplemental_dependency_receipts', []):
        path = ROOT / dependency['path']
        assert sha(path.read_bytes()) == dependency['sha256']
        record = read(path)
        raw_path = ROOT / record['result_path']
        assert sha(raw_path.read_bytes()) == record['result_sha256']
        raw = read(raw_path)
        sources_key = 'sources_path' if 'sources_path' in record else 'source_manifest_path'
        sources_hash_key = 'sources_sha256' if sources_key == 'sources_path' else 'source_manifest_sha256'
        frozen_path = ROOT / record[sources_key]
        frozen = read(frozen_path)
        assert sha(frozen_path.read_bytes()) == record[sources_hash_key]
        assert raw['status'] == 'passed_source_bound_types_axioms_imported_kernel'
        assert raw['kernel']['fresh'] and raw['kernel']['includes_imports']
        assert raw['source_sha256'] == {m: e['sha256'] for m, e in frozen['sources'].items()}
        for module, item in frozen['sources'].items():
            assert module not in prior['sources'] or prior['sources'][module] == item
            prior['sources'][module] = item
            accepted['source_sha256'][module] = item['sha256']
    sources, names, order = {}, {}, []

    def visit(module):
        if module == 'Std' or module in sources:
            return
        path = HERE / (module + '.lean') if module in NEW else HERE / prior['sources'][module]['path']
        data = path.read_bytes()
        assert data.startswith(b'module\n') and b'@[expose] public section' in data
        assert len(data.splitlines()) <= 10000
        if module not in NEW:
            assert sha(data) == accepted['source_sha256'][module]
        text = data.decode('utf-8')
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|implemented_by|extern)\b', text)
        for dependency in re.findall(r'^public import ([A-Za-z0-9_.]+)\s*$', text, re.M):
            visit(dependency)
        sources[module] = dict(path=path.relative_to(HERE).as_posix(), sha256=sha(data))
        namespace = re.findall(r'^namespace ([A-Za-z0-9_.]+)\s*$', text, re.M)
        assert len(namespace) == 1
        names[module] = [namespace[0] + '.' + n for n in re.findall(r"^theorem ([A-Za-z0-9_'.]+)(?=\s|\()", text, re.M)]
        order.append(module)

    visit(NEW[-1])
    frozen_path = HERE / (PREFIX + '_FROZEN.json')
    targets = {m: declarations((HERE / sources[m]['path']).read_bytes()) for m in NEW}
    if CONFIG.get('prehelper_target_freeze'):
        pin=CONFIG['prehelper_target_freeze']
        path=ROOT/pin['path']
        assert sha(path.read_bytes())==pin['sha256']
        target=read(path)
        module=Path(target['source']).stem
        assert target['frozen_before_supporting_modules'] and module in NEW
        assert json.loads(json.dumps(targets[module]))==target['targets']
    serialized = json.loads(json.dumps(targets))
    if attempt == 1:
        assert not frozen_path.exists()
        write(frozen_path, dict(algorithm_and_theorem_targets=serialized, first_sources={m: sources[m] for m in NEW},
                               card=CARD, maximum_submissions_per_unchanged_approach=6))
    else:
        originals=read(frozen_path)['algorithm_and_theorem_targets']
        for module in NEW:
            compare_declarations(CONFIG,module,{k:tuple(v) for k,v in originals[module].items()},targets[module])
    manifest = dict(schema_version=1, toolchain='leanprover/lean4:v4.35.0-rc3',
                    task=TASK, claim_ids=CLAIMS,
                    dependency_order=order, sources=sources, theorem_names=names,
                    roots=[NEW[-1]], source_pairs={m: p for m, p in prior.get('source_pairs', {}).items() if m in sources},
                    full_expected_runtime_proved=False, whole_paper_verified=False)
    write(HERE / (PREFIX + '_SOURCES.json'), manifest)
    out = HERE / 'evidence' / f'{CARD}_{attempt:02d}'
    out.mkdir(exist_ok=True)
    write(out / 'source_changes.json', dict(changed_sources={m: dict(sha256=sources[m]['sha256'], source_utf8=(HERE / sources[m]['path']).read_text(encoding='utf-8')) for m in NEW}))
    print(json.dumps(dict(modules=len(order), declarations=sum(map(len, names.values())),
                          new_declarations=sum(len(names[m]) for m in NEW),
                          frozen_target_text_bytes_unchanged=not any(CONFIG.get(k) for k in ['required_quoted_identifier_repairs','required_structure_binder_repairs','required_namespace_qualification_repairs','required_algorithm_layout_repairs','required_implicit_parameter_repairs']),
                          required_algorithm_layout_repairs=CONFIG.get('required_algorithm_layout_repairs',[]),
                          required_quote_repairs=CONFIG.get('required_quoted_identifier_repairs',[]),
                          required_structure_binder_repairs=CONFIG.get('required_structure_binder_repairs',[]),
                          required_namespace_qualification_repairs=CONFIG.get('required_namespace_qualification_repairs',[]))))


def accept(attempt, limits):
    out = HERE / 'evidence' / f'{CARD}_{attempt:02d}'
    manifest, result, launch = (read(out / p) for p in ['sources.json', 'result.json', 'launch.json'])
    assert result['status'] == 'passed_source_bound_types_axioms_imported_kernel'
    assert result['toolchain'] == 'leanprover/lean4:v4.35.0-rc3'
    assert result['source_manifest_sha256'] == launch['input_sha256']
    driver = HERE / 'evidence/request_audit_driver_v2.py'
    assert sha(driver.read_bytes()) == result['driver_sha256'] == launch['driver_sha256'] == '23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
    assert result['source_sha256'] == {m: e['sha256'] for m, e in manifest['sources'].items()}
    assert result['modules'] == manifest['dependency_order']
    assert result['theorem_names'] == [n for m in result['modules'] for n in manifest['theorem_names'][m]]
    for module, entry in manifest['sources'].items():
        assert sha((HERE / entry['path']).read_bytes()) == entry['sha256']
    targets = {m: declarations((HERE / manifest['sources'][m]['path']).read_bytes()) for m in NEW}
    originals=read(HERE / (PREFIX + '_FROZEN.json'))['algorithm_and_theorem_targets']
    for module in NEW:
        compare_declarations(CONFIG,module,{k:tuple(v) for k,v in originals[module].items()},targets[module])
    assert result['kernel']['fresh'] and result['kernel']['includes_imports'] and result['kernel']['status'] == 'passed'
    for file, field in [('kernel.log', None), ('PaperTypes.log', 'type_log_sha256'), ('PaperAxioms.log', 'axiom_log_sha256')]:
        assert sha((out / file).read_bytes()) == (result[field] if field else result['kernel']['log_sha256'])
    assert set(result['axioms']) == set(result['theorem_names'])
    assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in result['axioms'].values())
    reuse = result['reused_dependency_source']
    assert Path(reuse['folder']).name == 'codex-bfs-paper-20261114-s01-wordclients-06'
    assert reuse['result_sha256'] == sha((HERE / 'evidence/wordclients_06/result.json').read_bytes())
    assert result['resource_properties']['MemorySwapMax'] == '0'
    assert 0 < int(result['resource_properties']['MemoryMax']) <= 8000000000
    entry = read(HERE / 'evidence/firsthitjoin_03/sources.json')
    assert len(entry['sources']) == 605
    for item in entry['sources'].values():
        assert sha((HERE / item['path']).read_bytes()) == item['sha256']
    record = dict(status='accepted_mathematical_pseudocode_component',
                  card=CARD, attempt=attempt, result_path=(out / 'result.json').relative_to(ROOT).as_posix(),
                  profile=PROFILE.relative_to(ROOT).as_posix(), profile_sha256=sha(PROFILE.read_bytes()), task=TASK,
                  result_sha256=sha((out / 'result.json').read_bytes()),
                  sources_path=(out / 'sources.json').relative_to(ROOT).as_posix(), sources_sha256=sha((out / 'sources.json').read_bytes()),
                  modules=len(result['modules']), declarations=len(result['theorem_names']),
                  new_declarations=sum(len(manifest['theorem_names'][m]) for m in NEW),
                  new_theorems=[n for m in NEW for n in manifest['theorem_names'][m]],
                  algorithm_and_statement_freeze_sha256=sha((HERE / (PREFIX + '_FROZEN.json')).read_bytes()),
                  validator_source_sha256=sha(Path(__file__).read_bytes()),
                  accepted_entry_605_module_receipt_unchanged=True,
                  full_expected_runtime_proved=False, whole_paper_verified=False,
                  paper_claim_ids=CLAIMS, obligation_ids=CONFIG['obligation_ids'],
                  required_quoted_identifier_repairs=CONFIG.get('required_quoted_identifier_repairs',[]),
                  required_structure_binder_repairs=CONFIG.get('required_structure_binder_repairs',[]),
                  required_namespace_qualification_repairs=CONFIG.get('required_namespace_qualification_repairs',[]),
                  frozen_target_text_bytes_unchanged=not any(CONFIG.get(k) for k in ['required_quoted_identifier_repairs','required_structure_binder_repairs','required_namespace_qualification_repairs','required_algorithm_layout_repairs','required_implicit_parameter_repairs']),
                  remaining=CONFIG['remaining'],
                  resource_limits=limits)
    if CONFIG.get('prehelper_initializer_contract'):
        check_initializer_target(CONFIG)
        record.update(complete_initializer_proved=True,complete_initialized_history_proved=False,
                      prehelper_initializer_contract=CONFIG['prehelper_initializer_contract'])
    if attempt>6:
        record['strategy_review_sha256']=sha((HERE/(PREFIX+'_STRATEGY_REVIEW.json')).read_bytes())
    if CONFIG.get('required_algorithm_layout_repairs'):
        repairs=CONFIG['required_algorithm_layout_repairs']
        record.update(required_algorithm_layout_repairs=repairs,original_algorithm_text_bytes_unchanged=False,
            original_algorithm_tokens_preserved=True,all_original_theorem_statement_bytes_preserved=True,
            required_algorithm_layout_repair_sha256={name:sha((HERE/name).read_bytes()) for name in repairs})
    if CONFIG.get('required_namespace_qualification_repairs'):
        record['required_namespace_qualification_repair_sha256']={name:sha((HERE/name).read_bytes()) for name in CONFIG['required_namespace_qualification_repairs']}
    if CONFIG.get('required_implicit_parameter_repairs'):
        repairs=CONFIG['required_implicit_parameter_repairs']
        record.update(required_implicit_parameter_repairs=repairs,original_theorem_statement_text_bytes_unchanged=False,
            original_algorithm_definition_text_preserved=True,only_existing_implicit_width_was_qualified=True,
            required_implicit_parameter_repair_sha256={name:sha((HERE/name).read_bytes()) for name in repairs})
    write(HERE / (PREFIX + '_ACCEPTED.json'), record)
    verify_accepted_record(HERE / (PREFIX + '_ACCEPTED.json'))
    print(json.dumps({k: record[k] for k in ['status','attempt','modules','declarations','new_declarations']}))


def main():
    global NEW, CARD, PREFIX, TASK, CLAIMS, CONFIG, PROFILE
    limits = require_memory_budget(history=False)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['prepare', 'accept'])
    parser.add_argument('--profile', type=Path, required=True)
    parser.add_argument('--attempt', type=int, required=True)
    args = parser.parse_args()
    profile = args.profile.resolve()
    assert profile.is_relative_to(HERE)
    CONFIG = read(profile)
    check_reviewed_attempt(CONFIG['card'],args.attempt)
    PROFILE = profile
    CARD, PREFIX, NEW, TASK, CLAIMS = (CONFIG[k] for k in ['card','prefix','new_modules','task','paper_claim_ids'])
    assert re.fullmatch('[a-z0-9]+', CARD) and re.fullmatch('[A-Z_]+', PREFIX)
    assert NEW and len(NEW) == len(set(NEW)) and CLAIMS and CONFIG['obligation_ids']
    if args.mode == 'prepare':
        prepare(args.attempt)
    else:
        accept(args.attempt, limits)


if __name__ == '__main__':
    main()
