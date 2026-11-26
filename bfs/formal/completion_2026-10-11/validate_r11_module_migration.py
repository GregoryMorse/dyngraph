"""Check fresh module-migration evidence without transferring legacy receipts."""
from pathlib import Path
import hashlib, json, re, zipfile

def validate(h):
    root = h.parents[2]
    out = h / 'R11_module_migration_733_full'
    def read(path):
        return json.loads(path.read_text(encoding='utf-8-sig'))
    def sha(data):
        return hashlib.sha256(data).hexdigest()
    spec = read(out / 'manifest.json')
    launch = read(h / 'R06_R11_remote_733_launch.json')
    receipt = read(out / 'retrieval.json')
    assert sha((out / 'sources.zip').read_bytes()) == spec['input_archive_sha256'] == launch['input_archive_sha256']
    assert sha((out / 'results.zip').read_bytes()) == receipt['archive_sha256']
    assert launch['driver_sha256'] == sha((h / 'run_r06_r11_remote_733.py').read_bytes())
    assert launch['host'] == '157.181.172.111' and not launch['original_receipts_transferred']
    order = spec['dependency_order']
    assert len(order) == len(set(order)) == 831 and len(spec['draft_modules']) == 2
    assert not spec['unmigrated_development_modules']
    assert sum(map(len, spec['checked_theorems'].values())) == 436
    with zipfile.ZipFile(out / 'sources.zip') as inputs, zipfile.ZipFile(out / 'results.zip') as results:
        assert inputs.testzip() is None and results.testzip() is None
        assert json.loads(results.read('transport.json')) == spec
        submitted = json.loads(inputs.read('manifest.json'))
        assert submitted == {k: v for k, v in spec.items() if k != 'input_archive_sha256'}
        assert results.read('manifest.json') == inputs.read('manifest.json')
        assert sha(results.read('run_r06_r11_remote_733.py')) == launch['driver_sha256']
        budget = json.loads(results.read('budget.json'))
        assert (budget['memory_max_bytes'], budget['swap_max_bytes'], budget['job_timeout_seconds'], budget['source_timeout_seconds']) == (8000000000, 0, 3600, 300)
        assert budget['active_research_units'] == [launch['unit']]
        terminal = json.loads(results.read('terminal_unit.json'))
        assert terminal['MainPID'] == '0'
        progress = json.loads(results.read('progress.json'))
        assert progress['stage'] in ['complete', 'failed']
        full_order = order + spec['draft_modules']
        compiled = progress['compiled_modules']
        assert compiled == full_order[:len(compiled)] and len(compiled) <= len(full_order)
        for module in full_order:
            data = results.read('source/'+module+'.lean')
            assert data == inputs.read('source/'+module+'.lean')
            assert data.startswith(b'module\n') and len(data.splitlines()) <= 10000
            if module in spec['source_pairs']:
                pair = spec['source_pairs'][module]
                original = (root / pair['original_path']).read_bytes()
                assert sha(original) == pair['original_sha256']
                lines = original.decode('utf-8').splitlines(keepends=True)
                if original.startswith((b'module\n', b'module\r\n')):
                    expected = original
                else:
                    imports = [i for i, line in enumerate(lines) if re.fullmatch(r'import [A-Za-z0-9_.]+\s*', line)]
                    assert imports
                    for i in imports:
                        lines[i] = 'public '+lines[i]
                    lines.insert(max(imports)+1, '\n@[expose] public section\n\n')
                    expected = ('module\n'+''.join(lines)).encode('utf-8')
                assert data == expected and sha(data) == pair['migrated_sha256']
            else:
                assert sha(data) == spec['draft_sha256'][module]
            if module in compiled:
                log = results.read('compile_'+module+'.log')
                informational = {
                    'Boundary': '3e225dbd0bb5e0d03ce5b7378d4f0fbf108bed19a10f1eaa72c7bbd4344aff27',
                    'WordHashCommonBackendControlRefresh': '78a1d6d821b747c580bbe5e61f38f9efdff5a4277e29c0d6a3bbcb6fbb157242'}
                if log:
                    assert module in informational and sha(log) == informational[module]
                    assert not re.search(r'\b(?:warning|error):', log.decode('utf-8'))
                    if module == 'Boundary':
                        assert '#print axioms ' in data.decode('utf-8')
                    else:
                        assert 'set_option diagnostics true in' in data.decode('utf-8')
        names = [n for values in spec['checked_theorems'].values() for n in values]
        for module in spec['draft_modules']:
            text = inputs.read('source/'+module+'.lean').decode('utf-8')
            names += ['DynamicLexBFS.'+module+'.'+n for n in re.findall(r'^theorem ([A-Za-z0-9_]+)', text, re.M)]
        assert len(names) == len(set(names)) == 452
        if progress['stage'] == 'complete':
            report = json.loads(results.read('migration_pass.json'))
            assert len(compiled) == 833 and report['statements'] == 452
            assert not report['original_receipts_transferred'] and not report['full_imported_kernel_invoked']
            assert report['new_accepted_proof_credit'] == 0 and not report['whole_paper_verified']
            assert report['input_archive_sha256'] == spec['input_archive_sha256']
            assert '4.35.0-rc3,' in report['lean_version'] and '470d5ce1400764999581fd26d5d72b00d990b0f4' in report['lean_version']
            types = results.read('MigrationTypes.log').decode('utf-8')
            axioms = results.read('MigrationAxioms.log').decode('utf-8')
            for name in names:
                assert re.search(r'(?m)^@?'+re.escape(name)+r'(?=[\s:])', types), name
                found = re.findall("'"+re.escape(name)+r"' (?:depends on axioms: \[([^]]*)\]|(does not depend on any axioms))", axioms)
                assert len(found) == 1
                assert {a.strip() for a in found[0][0].split(',') if a.strip()} <= {'propext', 'Classical.choice', 'Quot.sound'}
            for audit in ['MigrationTypes', 'MigrationAxioms']:
                text = results.read('source/'+audit+'.lean')
                assert text.startswith(b'module\n') and len(text.splitlines()) <= 10000
        else:
            assert progress['status'] == 'failed' and not progress['whole_paper_verified']
    return dict(status='reconciled_separate_module_migration_evidence', attempt=733,
                dependency_modules=831, compiled_modules=len(compiled),
                dependency_migration_compilation_passed=len(compiled)>=831,
                hash_draft_and452_metadata_passed=progress['stage']=='complete',
                original_receipts_transferred=False, input_archive_sha256=spec['input_archive_sha256'],
                results_archive_sha256=receipt['archive_sha256'],
                full_imported_kernel_invoked=False, new_accepted_proof_credit=0, whole_paper_verified=False)

if __name__ == '__main__':
    import sys
    h = Path(__file__).resolve().parent
    sys.path.insert(0, str(h.parents[2] / 'bfs/formal'))
    from resource_limits import require_memory_budget
    require_memory_budget()
    value = validate(h)
    (h / 'R11_module_migration_733_full/validation.json').write_text(json.dumps(value, indent=2)+'\n')
    print(json.dumps(value))
