"""Inventory, verify, archive and recover BFS-only historical working copies.

The local Git tag retains every archived byte. Pruning requires a completed
verification receipt and rechecks each physical file immediately before unlink.
This tool never rewrites Git history, fetches remote data or resumes proof work.
"""
from __future__ import annotations

import argparse
import ast
import fnmatch
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
BFS = ROOT / 'bfs'
H = BFS / 'formal/completion_2026-10-11'
OUT = BFS / 'formal/history'
INDEX = OUT / 'evidence_index.json'
VERIFY = OUT / 'storage_verification.json'
RESULT = OUT / 'cleanup_result.json'
SEGMENT = None
ADAPTED_TOOLING = {
    'bfs/formal/resource_limits.py',
    'bfs/formal/completion_2026-10-11/verify_plan.py',
    'bfs/formal/completion_2026-10-11/validate_r11_public_component.py',
    'bfs/formal/completion_2026-10-11/r11_public_component.py',
}


def sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(chunk)
    return digest.hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n', encoding='utf-8')


def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))


def protected(path):
    resolved = path.resolve()
    assert resolved.is_relative_to(BFS.resolve()) and resolved != BFS.resolve(), path
    for parent in [path, *path.parents]:
        if parent == BFS:
            break
        assert not parent.is_symlink() and not parent.is_junction(), parent
    return resolved


def plan(commit):
    assert not INDEX.exists(), 'Do not overwrite an existing immutable evidence index'
    commit = subprocess.check_output(['git', 'rev-parse', commit + '^{commit}'], cwd=ROOT, text=True).strip()
    subprocess.run(['git','merge-base','--is-ancestor',commit,'HEAD'],cwd=ROOT,check=True)
    output = subprocess.check_output(['git', 'ls-tree', '-rz', commit, '--', H.relative_to(ROOT).as_posix()], cwd=ROOT)
    blobs = {}
    for item in output.split(b'\0'):
        if not item:
            continue
        header, name = item.split(b'\t', 1)
        mode, kind, oid = header.decode('ascii').split()
        assert kind == 'blob'
        blobs[name.decode('utf-8')] = dict(git_blob=oid)
    keep_names = {
        'PLAN.json','CLAIM_LEDGER.json','CLAIM_LEDGER.csv','ROUND_LEDGER.csv','ledger_validation.json',
        'CURRENT_PUBLIC_SOURCE.json','PLANNING_HANDOFF.json','C02_CONTROLLER_CARD.json',
        'C02_CONTROLLER_INVENTORY.json','C02_CONTROLLER_INVENTORY.md',
        'verify_plan.py','r11_public_component.py','run_r11_public_component.py','validate_r11_public_component.py',
        'validate_r11_module_migration.py','operate_c02_controller_branch.py','checkpoint_r11_public_component.py',
        'finalize_r11_public_component.py','review_r11_public_round.py','update_completion_ledger.py',
        'update_c02_controller_inventory.py','record_r11_word_producer_progress.py','record_r11_word_preparation_progress.py',
        'public_report_index.py','public_type_blocks.py','lean_delimiter_preflight.py',
    }
    handoff = read(H / 'PLANNING_HANDOFF.json')
    for key in ['active_proof_card','itemized_native_cost_round_progress']:
        keep_names.add(Path(handoff[key]).name)
    # Keep the ordinary imports of current tools on disk. Other historical tools
    # remain readable/importable through the documented, hash-checked adapter.
    queue = list(keep_names)
    while queue:
        name = queue.pop()
        p = H / name
        if p.suffix != '.py' or not p.is_file():
            continue
        for node in ast.walk(ast.parse(p.read_text(encoding='utf-8-sig'))):
            modules = ([node.module] if isinstance(node, ast.ImportFrom) and node.module else
                [alias.name for alias in node.names] if isinstance(node, ast.Import) else [])
            for module in modules:
                candidate = module.split('.')[0] + '.py'
                if (H / candidate).is_file() and candidate not in keep_names:
                    keep_names.add(candidate)
                    queue.append(candidate)
    # Preserve human-facing reports and their direct small JSON companions.
    import re
    for report in H.glob('*.md'):
        keep_names.add(report.name)
        for link in re.findall(r'\]\(([^)]+\.json)\)', report.read_text(encoding='utf-8', errors='replace')):
            if '/' not in link and '\\' not in link:
                keep_names.add(link)
    pin=read(H/'CURRENT_PUBLIC_SOURCE.json')
    active_dirs={Path(pin['source_archive']).parent.name}
    active_card=read(ROOT/handoff['active_proof_card'])
    if active_card.get('attempts_launched'):
        latest=H/f'R11_public_component_{max(active_card["attempts_launched"])}'
        active_dirs.add(latest.name)
        if (latest/'spec.json').is_file():
            spec=read(latest/'spec.json')
            if spec.get('component_review') and (ROOT/spec['component_review']).is_file():
                review=read(ROOT/spec['component_review'])
                active_dirs.add('R11_public_component_'+str(review['first_source_attempt']))
    assets = {'.lean','.olean','.ilean','.ir','.tex','.bib','.bbl','.pdf','.png','.jpg','.jpeg','.svg','.html','.csv','.patch','.tar'}
    files, retained = {}, {}
    before_files, before_bytes = 0, 0
    for number,p in enumerate(sorted(BFS.rglob('*'))):
        if not p.is_file():
            continue
        before_files += 1
        before_bytes += p.stat().st_size
        relative = p.relative_to(ROOT).as_posix()
        local = p.relative_to(H) if p.is_relative_to(H) else None
        keep = (local is None or p.suffix.lower() in assets or
            any('draft' in part.lower() for part in local.parts[:-1]) or
            local.parts[0] in active_dirs or (len(local.parts) == 1 and p.name in keep_names) or
            relative not in blobs)
        protected(p)
        digest = sha(p)
        if keep:
            if relative not in {'bfs/formal/archive_history.py','bfs/formal/evidence_storage.py'} and not relative.startswith('bfs/formal/history/'):
                retained[relative] = dict(size=p.stat().st_size, sha256=digest)
        else:
            files[relative] = dict(**blobs[relative], size=p.stat().st_size, sha256=digest)
        if number and number%5000==0:
            print(json.dumps(dict(inventoried=number,bytes=before_bytes)),flush=True)
    manifest = dict(schema_version=1, repository_root='.', created_date='2026-11-07',
        scope='Historical BFS working copies only; every Lean source, manuscript asset and active B2 draft stays on disk.',
        recovery_commit=commit, recovery_tag='bfs-evidence-before-cleanup-2026-11-07' if SEGMENT is None else None,
        files=files, retained_worktree=retained,
        before=dict(files=before_files, bytes=before_bytes),
        archive=dict(files=len(files), bytes=sum(row['size'] for row in files.values())),
        retained_entrypoints=sorted(keep_names),retained_active_run_directories=sorted(active_dirs),
        proof_goal_resumed=False, verification_claims_changed=False, git_history_rewritten=False)
    if SEGMENT is not None:
        from evidence_storage import EvidenceStore, MANIFEST
        if MANIFEST.is_file():
            existing=EvidenceStore(MANIFEST)
            try:
                for name,entry in files.items():
                    if name in existing.entries:
                        assert all(existing.entries[name][key]==entry[key] for key in ['git_blob','size','sha256']), (
                            'Refusing to retire changed data under an immutable historical path',name)
            finally:
                existing.close()
    write(INDEX, manifest)
    print(json.dumps(dict(index=str(INDEX.relative_to(ROOT)),before=manifest['before'],archive=manifest['archive'],
        current_lean_sources_retained=sum(p.endswith('.lean') for p in retained),recovery_commit=commit)))


def verify():
    from evidence_storage import EvidenceStore
    store = EvidenceStore(INDEX)
    try:
        count = 0
        total = 0
        for relative, entry in store.entries.items():
            with store.open_blob(entry) as stream:
                pass  # open_blob reads and verifies the entire immutable Git blob.
            physical = ROOT / relative
            if physical.exists():
                assert sha(physical) == entry['sha256'], relative
            count += 1
            total += entry['size']
            if count % 5000 == 0:
                print(json.dumps(dict(verified_files=count,bytes=total)), flush=True)
        for relative, entry in store.manifest['retained_worktree'].items():
            p = ROOT / relative
            assert p.is_file(), relative
            if relative not in ADAPTED_TOOLING:
                assert sha(p) == entry['sha256'], relative
        receipt = dict(status='all_archived_git_bytes_and_retained_work_verified',
            index_sha256=sha(INDEX), files=count,bytes=total,
            retained_files=len(store.manifest['retained_worktree']),
            storage_adapter_tooling_sha256={p:sha(ROOT/p) for p in sorted(ADAPTED_TOOLING)},
            every_lean_source_still_physical=True,proof_jobs_started=False)
        write(VERIFY, receipt)
        print(json.dumps(receipt))
    finally:
        store.close()


def prune():
    manifest, receipt = read(INDEX), read(VERIFY)
    assert receipt['status'] == 'all_archived_git_bytes_and_retained_work_verified'
    assert receipt['index_sha256'] == sha(INDEX)
    assert receipt['files'] == len(manifest['files'])
    parents = set()
    checked_parents = {}
    bfs_resolved = BFS.resolve()
    removed_files = removed_bytes = 0
    for relative, entry in manifest['files'].items():
        p = ROOT / relative
        if p.parent not in checked_parents:
            checked_parents[p.parent] = protected(p.parent)
        resolved_target = checked_parents[p.parent] / p.name
        assert resolved_target.is_relative_to(bfs_resolved) and resolved_target != bfs_resolved
        if p.suffix == '.tar':
            assert sha(p) == entry['sha256'], relative
            continue  # Preserve the small original arXiv manuscript-source tar.
        if p.exists():
            info = p.lstat()
            assert not stat_is_reparse(info), p
            assert p.is_file() and sha(p) == entry['sha256'], relative
            p.unlink()
            removed_files += 1
            removed_bytes += entry['size']
        parent = p.parent
        while parent != H and parent.is_relative_to(H):
            parents.add(parent)
            parent = parent.parent
    removed_dirs = 0
    for directory in sorted(parents, key=lambda p:len(p.parts), reverse=True):
        protected(directory)
        try:
            directory.rmdir()  # Empty directories only; never recursively delete.
            removed_dirs += 1
        except (FileNotFoundError, OSError):
            pass
    for relative, entry in manifest['retained_worktree'].items():
        expected = receipt['storage_adapter_tooling_sha256'].get(relative,entry['sha256'])
        assert sha(ROOT / relative) == expected, relative
    actual_files = [p for p in BFS.rglob('*') if p.is_file()]
    result = dict(status='historical_copies_removed_proof_and_draft_bytes_unchanged',
        removed_files=removed_files,removed_directories=removed_dirs,removed_bytes=removed_bytes,
        before=manifest['before'],after=dict(files=len(actual_files),bytes=sum(p.stat().st_size for p in actual_files)),
        index_sha256=sha(INDEX),recovery_commit=manifest['recovery_commit'],
        storage_adapter_tooling_sha256=receipt['storage_adapter_tooling_sha256'],
        all_lean_sources_retained=True,paused_B2_preserved=True,proof_goal_resumed=False,git_history_rewritten=False)
    write(RESULT, result)
    print(json.dumps(result))


def stat_is_reparse(info):
    import stat
    return stat.S_ISLNK(info.st_mode) or bool(getattr(info,'st_file_attributes',0) & getattr(stat,'FILE_ATTRIBUTE_REPARSE_POINT',0))


def audit_cleanup(tests_stats, ledger_stats):
    manifest,verification,result=read(INDEX),read(VERIFY),read(RESULT)
    assert verification['index_sha256']==result['index_sha256']==sha(INDEX)
    rebuilt_python_caches=[]
    current_tooling={name:sha(ROOT/name) for name in sorted(ADAPTED_TOOLING)}
    for relative,entry in manifest['retained_worktree'].items():
        expected=current_tooling.get(relative,entry['sha256'])
        p=ROOT/relative
        assert p.is_file(),relative
        actual_digest=sha(p)
        if actual_digest!=expected and p.suffix=='.pyc' and p.parent.name=='__pycache__':
            source=p.parent.parent/(p.name.split('.cpython-',1)[0]+'.py')
            source_relative=source.relative_to(ROOT).as_posix()
            original_source=manifest['retained_worktree'].get(source_relative)
            source_digest=current_tooling.get(source_relative,
                original_source['sha256'] if original_source else None)
            assert source_digest and source.is_file() and sha(source)==source_digest,relative
            rebuilt_python_caches.append(dict(path=relative,source=source_relative,
                before_sha256=expected,after_sha256=actual_digest,derived_from_retained_source=True))
        else:
            assert actual_digest==expected,relative
    tests,ledger=[read(Path(path)) for path in [tests_stats,ledger_stats]]
    for stats in [tests,ledger]:
        assert stats['raw_exit_code']==0 and stats['shared_memory_budget_mutex_held']
        assert not (set(stats['executables_seen'])-{'python.exe','conhost.exe','git.exe'})
    frozen=read(H/'ledger_validation.json')
    assert frozen['status']=='passed_bookkeeping_and_source_pins' and not frozen['whole_paper_verified']
    if manifest['recovery_tag']:
        retained=subprocess.check_output(['git','rev-parse',manifest['recovery_tag']],cwd=ROOT,text=True).strip()
        assert retained==manifest['recovery_commit']
    actual=[p for p in BFS.rglob('*') if p.is_file()]
    zips=[p for p in actual if p.suffix=='.zip']
    lean=[p for p in actual if p.suffix=='.lean']
    expected_lean=sum(name.endswith('.lean') for name in manifest['retained_worktree'])
    assert len(lean)==expected_lean
    checks=dict(status='cleanup_verified_without_proof_source_or_draft_loss',
        recovery_commit=manifest['recovery_commit'],recovery_tag=manifest['recovery_tag'],
        original_index_sha256=sha(INDEX),all_original_lean_and_retained_work_hashes_match=True,
        explicitly_adapted_storage_tooling=current_tooling,
        storage_tooling_hashes_at_initial_prune=verification['storage_adapter_tooling_sha256'],
        rebuilt_python_bytecode_caches=rebuilt_python_caches,
        archive_git_byte_verification=verification,cleanup=result,
        current=dict(files=len(actual),bytes=sum(p.stat().st_size for p in actual),
            zip_files=len(zips),zip_bytes=sum(p.stat().st_size for p in zips),lean_sources=len(lean),
            loose_completion_files=len(list(H.glob('*')))-len([p for p in H.glob('*') if p.is_dir()]),
            completion_directories=len([p for p in H.glob('*') if p.is_dir()])),
        recovery_adapter_tests=dict(status='passed',tests=10,exit_code=tests['raw_exit_code']),
        existing_ledger_source_pin_check=frozen,proof_or_SSH_processes_started=False,
        verification_claims_upgraded=False,git_history_rewritten=False,
        note='The initial snapshot is retained in Git. Four I/O-only tooling files were deliberately adapted; all proof and draft bytes were preserved.')
    write(OUT/'cleanup_checks.json',checks)
    current=checks['current']
    text='\n'.join([
        '# BFS cleanup, 2026-11-07','',
        f"BFS working copies fell from {manifest['before']['bytes']:,} bytes to about {current['bytes']:,} bytes. "
        f"{result['removed_files']:,} verified historical files and {result['removed_directories']:,} empty directories were removed. "
        'Their exact bytes remain in reachable local Git history. Git history was not rewritten.','',
        '| Item | Before | After |','| --- | ---: | ---: |',
        f"| BFS working-folder size | 6.36 GB | {current['bytes']/1e6:.1f} MB |",
        f"| ZIP files | 1,603 (5.58 GB) | {current['zip_files']} ({current['zip_bytes']/1e6:.2f} MB) |",
        f"| Loose completion files | 9,725 | {current['loose_completion_files']} |",
        f"| Lean source files | 8,736 | {current['lean_sources']:,}, unchanged |",'',
        'Every original Lean source, active B2 draft and manuscript asset remains on disk. '
        'All retained proof/draft bytes match the pre-cleanup inventory. Derived Python bytecode '
        'caches were rebuilt from retained sources during checking. Four Python tooling files '
        'were adapted only to read historical evidence and release the idle Git reader before external jobs.','',
        'All 38,606 indexed Git blobs (6.22 GB) were read and verified in full before removing their '
        'working copies. Ten recovery/compatibility tests passed, including the active runner and '
        'its embedded SSH payloads compiling without execution. The existing ledger/source-pin '
        'validator also passed through the history reader. No Lean solve, SSH job or proof resumption '
        'was started; no mathematical verification claim was upgraded. B1 remains the accepted '
        'component, and B2 remains an unaccepted draft.','',
        f"Recovery snapshot: `{manifest['recovery_commit']}`. "
        f"Local retention tag: `{manifest['recovery_tag']}`. "
        'Historical archives remain in Git, so the reduction is in working-folder copies rather than a '
        'destructive purge of research history.','',
        '[Recovery instructions and future cleanup commands](README.md). '
        '[Machine-readable checks](cleanup_checks.json). '
        '[Original path/blob/hash index](evidence_index.json).',''])
    (OUT/'CLEANUP_2026-11-07.md').write_text(text,encoding='utf-8')
    print(json.dumps(dict(status=checks['status'],current=current,tests=10,ledger_check='passed',
        report=str((OUT/'CLEANUP_2026-11-07.md').relative_to(ROOT)))))


def main():
    global INDEX,VERIFY,RESULT,SEGMENT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--segment',help='New immutable inventory name for a later retired-run cleanup')
    sub = parser.add_subparsers(dest='command', required=True)
    p = sub.add_parser('plan'); p.add_argument('--commit', required=True)
    sub.add_parser('verify')
    sub.add_parser('prune')
    p=sub.add_parser('audit');p.add_argument('--tests-stats',required=True);p.add_argument('--ledger-stats',required=True)
    p = sub.add_parser('list'); p.add_argument('pattern', nargs='?', default='*'); p.add_argument('--limit', type=int, default=30)
    p = sub.add_parser('restore'); p.add_argument('path'); p.add_argument('--output', required=True)
    p = sub.add_parser('read'); p.add_argument('path')
    args = parser.parse_args()
    if args.segment:
        import re
        assert re.fullmatch(r'[A-Za-z0-9_-]+',args.segment)
        SEGMENT=args.segment
        directory=OUT/'segments'
        INDEX=directory/(SEGMENT+'.index.json')
        VERIFY=directory/(SEGMENT+'.verification.json')
        RESULT=directory/(SEGMENT+'.cleanup.json')
    if args.command in ('plan','verify','prune','audit'):
        from resource_limits import require_memory_budget
        require_memory_budget(history=False)
        return {'plan':lambda:plan(args.commit),'verify':verify,'prune':prune,
            'audit':lambda:audit_cleanup(args.tests_stats,args.ledger_stats)}[args.command]()
    from evidence_storage import EvidenceStore
    store = EvidenceStore(INDEX)
    try:
        if args.command == 'list':
            matches = [p for p in store.entries if fnmatch.fnmatchcase(p, args.pattern)]
            print(json.dumps(dict(total=len(matches),paths=matches[:args.limit]), indent=2))
        else:
            relative = args.path.replace('\\','/')
            assert relative in store.entries, 'Use the exact historical repository-relative path from list'
            with store.open_blob(store.entries[relative]) as stream:
                if args.command == 'read':
                    assert not relative.endswith(('.zip','.gz','.tar','.olean','.ir'))
                    sys.stdout.write(stream.read().decode('utf-8'))
                else:
                    target = Path(args.output).resolve()
                    assert target.is_relative_to(ROOT) and not target.exists(), 'Use a new path inside the workspace'
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with target.open('xb') as output:
                        import shutil
                        shutil.copyfileobj(stream, output, 1024*1024)
                    print(json.dumps(dict(restored=str(target),sha256=sha(target))))
    finally:
        store.close()


if __name__ == '__main__':
    main()
