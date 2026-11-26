"""Freeze/check the minimal mathematical first-hit suffix component.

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
from round_hygiene import declarations

NEW = ['PaperFirstHitPass', 'PaperFirstHitReset', 'PaperFirstHitFinish']
sha = lambda data: hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n', encoding='utf-8', newline='\n')


def prepare(attempt):
    prior = read(HERE / 'evidence/wordclients_06/sources.json')
    accepted = read(HERE / 'evidence/wordclients_06/result.json')
    assert accepted['status'] == 'passed_source_bound_types_axioms_imported_kernel'
    assert accepted['kernel']['fresh'] and accepted['kernel']['includes_imports']
    assert accepted['source_sha256'] == {m: e['sha256'] for m, e in prior['sources'].items()}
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

    visit('PaperFirstHitFinish')
    frozen_path = HERE / 'SUFFIX_MATH_FROZEN.json'
    targets = {m: declarations((HERE / sources[m]['path']).read_bytes()) for m in NEW}
    serialized = json.loads(json.dumps(targets))
    if attempt == 1:
        assert not frozen_path.exists()
        write(frozen_path, dict(algorithm_and_theorem_targets=serialized, first_sources={m: sources[m] for m in NEW},
                               card='suffixmath', maximum_submissions_per_unchanged_approach=6))
    else:
        assert read(frozen_path)['algorithm_and_theorem_targets'] == serialized, 'Frozen target or algorithm changed'
    manifest = dict(schema_version=1, toolchain='leanprover/lean4:v4.35.0-rc3',
                    task='D1/S03: SAME actual first-hit suffix and stored-row scratch reset, exact original tree, fresh scratch and complete O(s+e+1) scalar-word/plain-request charge. No new whole-claim closure or dictionary expectation/space assertion.',
                    claim_ids=['LEX:thm:complexity','LEX:lem:aux','LEX:lem:correction','LEX:extra:reclamation'],
                    dependency_order=order, sources=sources, theorem_names=names,
                    roots=['PaperFirstHitFinish'], source_pairs={m: p for m, p in prior.get('source_pairs', {}).items() if m in sources},
                    full_expected_runtime_proved=False, whole_paper_verified=False)
    write(HERE / 'SUFFIX_MATH_SOURCES.json', manifest)
    out = HERE / 'evidence' / f'suffixmath_{attempt:02d}'
    out.mkdir(exist_ok=True)
    write(out / 'source_changes.json', dict(changed_sources={m: dict(sha256=sources[m]['sha256'], source_utf8=(HERE / sources[m]['path']).read_text(encoding='utf-8')) for m in NEW}))
    print(json.dumps(dict(modules=len(order), declarations=sum(map(len, names.values())),
                          new_declarations=sum(len(names[m]) for m in NEW), frozen_targets_unchanged=True)))


def accept(attempt, limits):
    out = HERE / 'evidence' / f'suffixmath_{attempt:02d}'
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
    assert json.loads(json.dumps(targets)) == read(HERE / 'SUFFIX_MATH_FROZEN.json')['algorithm_and_theorem_targets']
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
    record = dict(status='accepted_same_first_hit_suffix_and_paid_scratch_reset',
                  card='suffixmath', attempt=attempt, result_path=(out / 'result.json').relative_to(ROOT).as_posix(),
                  result_sha256=sha((out / 'result.json').read_bytes()),
                  sources_path=(out / 'sources.json').relative_to(ROOT).as_posix(), sources_sha256=sha((out / 'sources.json').read_bytes()),
                  modules=len(result['modules']), declarations=len(result['theorem_names']),
                  new_declarations=sum(len(manifest['theorem_names'][m]) for m in NEW),
                  new_theorems=[n for m in NEW for n in manifest['theorem_names'][m]],
                  algorithm_and_statement_freeze_sha256=sha((HERE / 'SUFFIX_MATH_FROZEN.json').read_bytes()),
                  validator_source_sha256=sha(Path(__file__).read_bytes()),
                  accepted_entry_605_module_receipt_unchanged=True,
                  full_expected_runtime_proved=False, whole_paper_verified=False,
                  remaining='D1 head/boundary trace coverage, D2/D3 whole-update/history expectation, D4 global domains/model space, corrected components, ordinary BFS and S08.',
                  resource_limits=limits)
    write(HERE / 'SUFFIX_MATH_ACCEPTED.json', record)
    print(json.dumps({k: record[k] for k in ['status','attempt','modules','declarations','new_declarations']}))


def main():
    limits = require_memory_budget(history=False)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['prepare', 'accept'])
    parser.add_argument('--attempt', type=int, required=True)
    args = parser.parse_args()
    assert 1 <= args.attempt <= 6
    if args.mode == 'prepare':
        prepare(args.attempt)
    else:
        accept(args.attempt, limits)


if __name__ == '__main__':
    main()
