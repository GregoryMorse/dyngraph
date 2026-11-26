"""Recovery/compatibility tests required before removing historical evidence."""
from pathlib import Path
import hashlib
import importlib
import json
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
import zipfile

from resource_limits import require_memory_budget
require_memory_budget(history=False)
from evidence_storage import (EvidenceStore, activate_history, load_retired_checkout,
                              read_checkout_evidence, release_history_reader, ROOT, MANIFEST)


class EvidenceRecoveryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retired = load_retired_checkout()
        cls.original = read_checkout_evidence(MANIFEST, retired)
        cls.index = json.loads(cls.original)
        cls.prefix = ROOT/'bfs/formal/history/adapter-selftest'
        cls.work = tempfile.TemporaryDirectory(prefix='bfs-history-tests-')
        cls.local_manifest = Path(cls.work.name)/'index.json'
        original_zip = next((p,e) for p,e in cls.index['files'].items() if p.endswith('/sources.zip') and e['size']>100000)
        metadata = next((p,e) for p,e in cls.index['files'].items() if p.endswith('/spec.json'))
        source = ROOT/'bfs/formal/completion_2026-10-11/public_type_blocks.py'
        oid = subprocess.check_output(['git','rev-parse',cls.index['recovery_commit']+':'+source.relative_to(ROOT).as_posix()],cwd=ROOT,text=True).strip()
        source_bytes = read_checkout_evidence(source, retired)
        source_entry = dict(git_blob=oid,size=len(source_bytes),sha256=hashlib.sha256(source_bytes).hexdigest())
        dependency = source.with_name('public_report_index.py')
        dep_oid = subprocess.check_output(['git','rev-parse',cls.index['recovery_commit']+':'+dependency.relative_to(ROOT).as_posix()],cwd=ROOT,text=True).strip()
        dependency_bytes = read_checkout_evidence(dependency, retired)
        dependency_entry = dict(git_blob=dep_oid,size=len(dependency_bytes),sha256=hashlib.sha256(dependency_bytes).hexdigest())
        cls.zip_entry = original_zip[1]
        cls.meta_entry = metadata[1]
        cls.zpath = cls.prefix/'R11_ArchiveCase_99/sources.zip'
        cls.mpath = cls.prefix/'R11_ArchiveCase_99/metadata.json'
        cls.py_path = cls.prefix/'history_selftest_module.py'
        cls.physical = Path(cls.work.name)/'physical.json'
        cls.physical.write_bytes(cls.original)
        files = {p.relative_to(ROOT).as_posix():e for p,e in [
            (cls.zpath,cls.zip_entry),(cls.mpath,cls.meta_entry),(cls.py_path,source_entry),
            (cls.prefix/'public_report_index.py',dependency_entry),
        ]}
        cls.local_manifest.write_text(json.dumps(dict(schema_version=1,repository_root='.',files=files)),encoding='utf-8')
        cls.store = activate_history(cls.local_manifest)

    @classmethod
    def tearDownClass(cls):
        cls.store.close()
        cls.work.cleanup()

    def test_exact_git_bytes_and_zip(self):
        self.assertEqual(hashlib.sha256(self.zpath.read_bytes()).hexdigest(), self.zip_entry['sha256'])
        with zipfile.ZipFile(self.zpath) as archive:
            member = next(n for n in archive.namelist() if n.endswith('.lean'))
            self.assertTrue(archive.read(member))
        self.assertTrue(self.store.entry(self.zpath))

    def test_zip_member_outlives_archive_context(self):
        archive=zipfile.ZipFile(self.zpath)
        name=next(n for n in archive.namelist() if n.endswith('.lean'))
        member=archive.open(name)
        archive.close()
        try:
            self.assertTrue(member.read())
        finally:
            member.close()

    def test_followup_inventory_keeps_live_pin_freeze_and_latest(self):
        import archive_history as archive
        import contextlib
        import io
        with tempfile.TemporaryDirectory(prefix='bfs-history-plan-test-',dir=ROOT/'tmp') as name:
            root=Path(name)
            self.assertTrue(root.resolve().is_relative_to((ROOT/'tmp').resolve()))
            bfs=root/'bfs'
            h=bfs/'formal/completion_2026-10-11'
            h.mkdir(parents=True)
            def save(relative,data):
                target=root/relative
                target.parent.mkdir(parents=True,exist_ok=True)
                target.write_text(json.dumps(data),encoding='utf-8')
            stem='bfs/formal/completion_2026-10-11/'
            save(stem+'PLANNING_HANDOFF.json',dict(active_proof_card=stem+'card.json',
                itemized_native_cost_round_progress=stem+'progress.json'))
            save(stem+'card.json',dict(attempts_launched=[22]))
            save(stem+'CURRENT_PUBLIC_SOURCE.json',dict(source_archive=stem+'R11_public_component_20/sources.zip'))
            save(stem+'R11_public_component_22/spec.json',dict(component_review=stem+'review.json'))
            save(stem+'review.json',dict(first_source_attempt=21))
            rows=[]
            for number in [19,20,21,22]:
                relative=stem+f'R11_public_component_{number}/sources.zip'
                save(relative,dict(value=number))
                rows.append(('100644 blob '+'1'*40+'\t'+relative+'\0').encode())
            save(stem+'drafts/Keep.lean',dict(retain='source'))
            out=bfs/'formal/history'
            index=out/'fixture.index.json'
            def git_output(command,**kwargs):
                return 'c'*40+'\n' if command[1]=='rev-parse' else b''.join(rows)
            with mock.patch.multiple(archive,ROOT=root,BFS=bfs,H=h,OUT=out,INDEX=index,SEGMENT=None), \
                mock.patch.object(archive.subprocess,'check_output',side_effect=git_output), \
                mock.patch.object(archive.subprocess,'run'), contextlib.redirect_stdout(io.StringIO()):
                archive.plan('HEAD')
            result=json.loads(index.read_text(encoding='utf-8'))
            self.assertEqual(set(result['files']),{stem+'R11_public_component_19/sources.zip'})
            self.assertEqual(set(result['retained_active_run_directories']),
                {'R11_public_component_20','R11_public_component_21','R11_public_component_22'})

    def test_virtual_paths_preserve_case_and_globs(self):
        self.assertTrue(self.mpath.exists())
        self.assertTrue(self.mpath.is_file())
        self.assertEqual(self.mpath.stat().st_size,self.meta_entry['size'])
        self.assertTrue(self.mpath.parent.is_dir())
        directories = list(self.prefix.glob('R11_ArchiveCase_*'))
        self.assertEqual([p.name for p in directories],['R11_ArchiveCase_99'])
        self.assertEqual(int(directories[0].name.removeprefix('R11_ArchiveCase_')),99)
        self.assertEqual(list(self.prefix.glob('**/*.json')),[self.mpath])
        self.assertEqual(set(self.mpath.parent.iterdir()),{self.zpath,self.mpath})
        self.assertEqual(list(self.prefix.glob('r11_archivecase_*',case_sensitive=True)),[])
        self.assertEqual(hashlib.sha256(self.mpath.read_bytes()).hexdigest(),self.meta_entry['sha256'])
        self.assertFalse(self.zpath.samefile(self.mpath))
        self.assertTrue(self.zpath.samefile(self.zpath))

    def test_import_and_runpy_read_exact_historical_source(self):
        sys.path.insert(0,str(self.prefix))
        try:
            module=importlib.import_module('history_selftest_module')
            self.assertTrue(callable(module.index_type_blocks))
            result=runpy.run_path(str(self.py_path),run_name='history_selftest_run')
            self.assertTrue(callable(result['index_type_blocks']))
        finally:
            sys.path.remove(str(self.prefix))

    def test_physical_files_win_and_writes_are_rejected(self):
        release_history_reader()
        self.assertEqual(read_checkout_evidence(self.physical, {}),self.original)
        self.assertEqual(read_checkout_evidence(MANIFEST, load_retired_checkout()),self.original)
        with self.assertRaises(PermissionError):
            self.mpath.write_text('overwrite',encoding='utf-8')
        self.assertIsNone(self.store.entry(ROOT/'lnf/formal/AGENTS.md'))

    def test_bad_digest_fails_closed(self):
        entry=dict(self.meta_entry,sha256='0'*64)
        with self.assertRaisesRegex(OSError,'SHA-256'):
            self.store.open_blob(entry)

    def test_active_entrypoints_and_remote_payloads_compile(self):
        import ast
        directory=ROOT/'bfs/formal/completion_2026-10-11'
        names=['r11_public_component.py','operate_c02_controller_branch.py',
            'checkpoint_r11_public_component.py','finalize_r11_public_component.py',
            'verify_plan.py','validate_r11_public_component.py']
        for name in names:
            source=read_checkout_evidence(directory/name, load_retired_checkout())
            tree=ast.parse(source,filename=name)
            compile(tree,name,'exec')
            if name=='r11_public_component.py':
                payloads=[node.value for node in ast.walk(tree) if isinstance(node,ast.Constant)
                    and isinstance(node.value,str) and '\n' in node.value
                    and node.value.lstrip().startswith(('import ','from '))]
                self.assertTrue(payloads)
                for index,payload in enumerate(payloads):
                    compile(payload,f'{name}:embedded-payload-{index}','exec')

    def test_reader_can_release_child_quota_and_reopen(self):
        self.mpath.read_bytes()
        self.assertIsNotNone(self.store.process)
        release_history_reader()
        self.assertIsNone(self.store.process)
        self.assertEqual(hashlib.sha256(self.mpath.read_bytes()).hexdigest(),self.meta_entry['sha256'])

    def test_segments_extend_history_without_relabelling(self):
        extra=Path(self.work.name)/'extra.index.json'
        relative=(self.prefix/'later.json').relative_to(ROOT).as_posix()
        extra.write_text(json.dumps(dict(schema_version=1,repository_root='.',files={relative:self.meta_entry})),encoding='utf-8')
        merged=EvidenceStore(self.local_manifest,extra_indexes=[extra])
        self.assertEqual(merged.entries[relative],self.meta_entry)
        merged.close()
        original=self.mpath.relative_to(ROOT).as_posix()
        extra.write_text(json.dumps(dict(schema_version=1,repository_root='.',files={original:dict(self.meta_entry,sha256='0'*64)})),encoding='utf-8')
        with self.assertRaisesRegex(ValueError,'relabel'):
            EvidenceStore(self.local_manifest,extra_indexes=[extra])


if __name__=='__main__':
    unittest.main()
