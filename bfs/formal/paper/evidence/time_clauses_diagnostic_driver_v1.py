"""Server-side fresh Lean audit for the paper graph closure; no research agent.

Run only in its isolated systemd service with the established 8 GB/no-swap cap.
Compilation, exact type/axiom output and fresh imported-kernel replay have
separate stages. Failed diagnostics do not confer any paper proof credit.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
import zipfile

ROOT = Path(__file__).resolve().parent


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write(name, value):
    (ROOT/name).write_text(json.dumps(value,indent=2)+'\n')


def main():
    assert ROOT.parent == Path.home() and ROOT.name.startswith('codex-bfs-paper-')
    unit = ROOT.name+'.service'
    props = dict(l.split('=',1) for l in subprocess.check_output(
        ['systemctl','--user','show',unit,'--property=MemoryMax','--property=MemorySwapMax',
         '--property=MainPID','--property=TasksMax'],text=True).splitlines())
    assert int(props['MemoryMax']) <= 8000000000 and int(props['MemoryMax']) > 0
    assert props['MemorySwapMax']=='0' and props['MainPID']==str(os.getpid())
    assert int(props['TasksMax']) <= 512
    lean = Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean'
    checker = lean.with_name('leanchecker')
    assert lean.is_file() and checker.is_file()
    build = ROOT/'build'
    build.mkdir(exist_ok=False)
    with zipfile.ZipFile(ROOT/'input.zip') as z:
        manifest = json.loads(z.read('sources.json'))
        assert manifest['toolchain']=='leanprover/lean4:v4.35.0-rc3'
        for module in manifest['dependency_order']:
            assert re.fullmatch(r'[A-Za-z0-9_]+',module)
            data = z.read('source/'+module+'.lean')
            assert sha(data)==manifest['sources'][module]['sha256']
            assert data.startswith(b'module\n') and b'@[expose] public section' in data
            assert len(data.splitlines()) <= 10000
            source=data.decode('utf-8')
            assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|implemented_by|extern)\b',source),module
            (build/(module+'.lean')).write_bytes(data)
    env=dict(os.environ, LEAN_PATH=str(build), PATH=str(lean.parent)+os.pathsep+os.environ.get('PATH',''))
    version=subprocess.check_output([str(lean),'--version'],text=True,env=env)
    assert '4.35.0-rc3' in version
    compiled=[]
    reused=[]
    progress=dict(stage='compile',compiled_modules=compiled,source_manifest_sha256=sha((ROOT/'input.zip').read_bytes()))
    started=time.time()
    def call(args,label):
        log=ROOT/(label+'.log')
        with log.open('w') as stream:
            p=subprocess.run(args,cwd=build,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=600)
        if p.returncode:
            write('failure.json',dict(stage=progress['stage'],module=label,exit_code=p.returncode,
                  diagnostics=log.read_text()[-16000:]))
            progress['stage']='failed';write('progress.json',progress)
            raise RuntimeError('Lean audit failed: '+label)
        return log.read_text()
    flags=['--memory=7168','-j1','-DwarningAsError=true']
    reuse=manifest.get('reuse_fresh_dependencies')
    if reuse:
        previous=Path(reuse['folder'])
        assert previous.parent==ROOT.parent and previous!=ROOT
        assert previous.name=='codex-bfs-paper-20261117-s04-initializeddomain-final-02'
        assert sha((previous/'input.zip').read_bytes())==reuse['input_sha256']
        assert sha((previous/'result.json').read_bytes())==reuse['result_sha256']
        prior_progress=json.loads((previous/'progress.json').read_text())
        with zipfile.ZipFile(previous/'input.zip') as z:
            prior_manifest=json.loads(z.read('sources.json'))
        prior_receipt=json.loads((previous/'result.json').read_text())
        assert prior_receipt['status']=='passed_source_bound_types_axioms_imported_kernel'
        assert prior_receipt['kernel']['fresh'] and prior_receipt['kernel']['includes_imports']
        assert prior_receipt['kernel']['status']=='passed'
        assert sha((previous/'audit_driver.py').read_bytes())==prior_receipt['driver_sha256']
        assert prior_receipt['source_manifest_sha256']==reuse['input_sha256']
        assert prior_receipt['source_sha256']=={m:e['sha256'] for m,e in prior_manifest['sources'].items()}
        assert prior_manifest['toolchain']==manifest['toolchain']
        assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in prior_receipt['axioms'].values())
        assert sha((previous/'kernel.log').read_bytes())==prior_receipt['kernel']['log_sha256']
        for filename,key in [('PaperTypes.log','type_log_sha256'),('PaperAxioms.log','axiom_log_sha256')]:
            assert sha((previous/filename).read_bytes())==prior_receipt[key]
        for module in manifest['dependency_order']:
            old=prior_manifest['sources'].get(module)
            imports=set(re.findall(r'^public import ([A-Za-z0-9_.]+)\s*$',(build/(module+'.lean')).read_text(),re.M))
            if old is None or old['sha256']!=manifest['sources'][module]['sha256'] or not imports<=(set(reused)|{'Std'}):
                continue
            assert module in prior_progress['compiled_modules']
            assert sha((previous/'build'/(module+'.lean')).read_bytes())==old['sha256']
            for suffix in ['.olean','.olean.private','.olean.server']:
                old_object=previous/'build'/(module+suffix)
                assert old_object.is_file(),old_object
                assert sha(old_object.read_bytes())==prior_receipt['object_sha256'][old_object.name],old_object
                shutil.copyfile(old_object,build/old_object.name)
            reused.append(module)
    failures=[]
    blocked=set()
    skipped=[]
    for module in manifest['dependency_order']:
        progress['current_module']=module;write('progress.json',progress)
        imports=set(re.findall(r'^public import ([A-Za-z0-9_.]+)\s*$',(build/(module+'.lean')).read_text(),re.M))
        if imports & blocked:
            blocked.add(module);skipped.append(module)
            progress['skipped_dependent_modules']=skipped
            write('progress.json',progress)
            continue
        if module not in reused:
            try:
                call([str(lean),*flags,'-o',module+'.olean',module+'.lean'],'compile_'+module)
            except RuntimeError:
                # Only independent compile diagnostics continue. Resource or
                # process timeouts are not caught or bypassed here.
                failures.append(json.loads((ROOT/'failure.json').read_text()))
                blocked.add(module)
                progress['stage']='compile'
                progress['failed_modules']=[f['module'] for f in failures]
                write('progress.json',progress)
                continue
        compiled.append(module)
    if failures:
        write('failure.json',dict(stage='compile',module=failures[0]['module'],exit_code=1,
            failed_modules=[f['module'] for f in failures],skipped_dependent_modules=skipped,
            diagnostics='\n'.join(f['module']+':\n'+f['diagnostics'] for f in failures)))
        progress['stage']='failed';write('progress.json',progress)
        raise RuntimeError('Lean compilation failed; type/axiom/kernel stages were not run')
    assert not blocked and not skipped
    assert compiled==manifest['dependency_order']
    progress['stage']='diagnostic_compilation_complete';write('progress.json',progress)
    write('diagnostic.json',dict(status='compile_only_no_acceptance',modules=compiled,reused=reused,
        source_sha256={m:e['sha256'] for m,e in manifest['sources'].items()},
        source_manifest_sha256=sha((ROOT/'input.zip').read_bytes()),
        driver_sha256=sha(Path(__file__).read_bytes()),resource_properties=props,
        full_type_axiom_kernel_audit_performed=False,whole_paper_verified=False))
    write('failure.json',dict(stage='acceptance_not_run',module='full_audit_required',exit_code=0,failed_modules=[],
        diagnostics='Diagnostic compilation passed. Exact-type/axiom/fresh-kernel acceptance was not run. No acceptance credit.'))


if __name__=='__main__':
    try:
        main()
    except BaseException as exc:
        if not (ROOT/'failure.json').exists():
            write('failure.json',dict(error=repr(exc)))
        raise
