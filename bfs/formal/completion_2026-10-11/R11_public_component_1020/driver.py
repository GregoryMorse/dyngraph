"""Check new public-module proofs against an exact, independently checked cache."""
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, time, zipfile

ROOT = Path(__file__).resolve().parent
assert ROOT.parent == Path.home() and ROOT.name.startswith('codex-bfs-public-')
UNIT = ROOT.name+'.service'
started = time.monotonic()
compiled, reused, skipped = [], [], []
failed = {}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(path):
    return json.loads(path.read_text())

def dump(name, value):
    temporary = ROOT / (name+'.part')
    temporary.write_text(json.dumps(value, indent=2)+'\n')
    temporary.replace(ROOT / name)

def budget():
    group = next(line[3:] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
    cg = Path('/sys/fs/cgroup') / group.lstrip('/')
    assert int((cg / 'memory.max').read_text()) == 8000000000
    assert (cg / 'memory.swap.max').read_text().strip() == '0' and int((cg / 'pids.max').read_text()) <= 512
    units = subprocess.check_output(['systemctl', '--user', 'list-units', '--type=service',
                                    '--state=running', '--no-legend', '--plain'], text=True)
    units = [line.split()[0] for line in units.splitlines() if line.split() and line.split()[0].startswith('codex-')]
    assert units == [UNIT], units
    return dict(memory_max_bytes=8000000000, swap_max_bytes=0, job_timeout_seconds=3600,
                source_timeout_seconds=300, pids_max=int((cg / 'pids.max').read_text()),
                memory_peak_bytes=int((cg / 'memory.peak').read_text()), active_research_units=units)

def progress(stage, **extra):
    dump('progress.json', dict(stage=stage, compiled_modules=compiled, reused_modules=reused,
                               failed_modules=list(failed), skipped_modules=skipped,
                               elapsed_seconds=time.monotonic()-started, budget=budget(),
                               new_accepted_proof_credit=0, whole_paper_verified=False, **extra))

try:
    dump('budget.json', budget())
    transport = read(ROOT / 'transport.json')
    assert sha(ROOT / 'sources.zip') == transport['input_archive_sha256']
    with zipfile.ZipFile(ROOT / 'sources.zip') as archive:
        assert all(not Path(name).is_absolute() and '..' not in Path(name).parts for name in archive.namelist())
        archive.extractall(ROOT)
    spec = read(ROOT / 'manifest.json')
    assert not spec['whole_paper_verified'] and spec['new_accepted_proof_credit'] == 0
    assert spec['toolchain'] == 'leanprover/lean4:v4.35.0-rc3'
    assert spec['inner_kernel_timeout_seconds'] == 1800 and not spec['full_imported_kernel_invoked']
    build = ROOT / 'source'
    cache = Path(spec['cache_folder'])
    assert cache.parent == Path.home() and cache != ROOT
    assert sha(cache / spec['cache_report_name']) == spec['cache_report_sha256']
    assert sha(cache / spec['cache_driver_name']) == spec['cache_driver_sha256']
    old_progress = read(cache / 'progress.json')
    cache_report = read(cache / spec['cache_report_name'])
    if cache_report['status'] == 'fresh_dependency_prefix_compiled_not_whole_component':
        assert old_progress['stage'] == 'failed'
        assert old_progress['compiled_modules'][:len(spec['dependency_order'])] == spec['dependency_order']
        assert cache_report['dependency_order'] == spec['dependency_order']
        assert cache_report['source_sha256'] == {m: spec['source_sha256'][m] for m in spec['dependency_order']}
        assert not cache_report['type_and_axiom_metadata_checked']
    else:
        assert old_progress['stage'] == 'complete' and old_progress['status'] == 'passed'
    for module in spec['dependency_order']:
        source = build / (module+'.lean')
        assert sha(source) == spec['source_sha256'][module] == sha(cache / 'source' / source.name)
        objects = {name: digest for name, digest in spec['cache_object_sha256'].items()
                   if name.startswith(module+'.olean')}
        assert module+'.olean' in objects and module+'.olean.private' in objects and module+'.olean.server' in objects
        for name, digest in objects.items():
            assert '/' not in name and '\\' not in name and sha(cache / 'source' / name) == digest
            shutil.copyfile(cache / 'source' / name, build / name)
        reused.append(module)
    lean = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean'
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_STACK_SIZE_KB='65536',
               PATH=str(lean.parent)+os.pathsep+os.environ.get('PATH', ''))

    def run(args, label):
        budget()
        remaining = min(300, 3540-(time.monotonic()-started))
        assert remaining > 0
        with (ROOT / (label+'.log')).open('w') as log:
            return subprocess.run([str(lean), '--memory=7168', '-j1', *args], cwd=build, env=env,
                                  stdout=log, stderr=subprocess.STDOUT, timeout=remaining).returncode

    assert run(['--version'], 'version') == 0
    version = (ROOT / 'version.log').read_text()
    assert 'version 4.35.0-rc3,' in version and '470d5ce1400764999581fd26d5d72b00d990b0f4' in version
    order = spec['dependency_order'] + spec['new_modules']
    assert len(order) == len(set(order)) == len(spec['source_sha256'])
    for module in order:
        source = build / (module+'.lean')
        assert sha(source) == spec['source_sha256'][module]
        text = source.read_text()
        assert text.startswith('module\n') and len(text.splitlines()) <= 10000
        if module in spec['dependency_order']:
            continue
        assert '@[expose] public section' in text and 'public import ' in text
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|elab|macro|syntax|implemented_by|extern)\b|debug\.', text)
        assert not re.search(r'set_option\s+(maxRecDepth|maxHeartbeats|maxMemory)', text)
        names = ['DynamicLexBFS.'+module+'.'+n for n in re.findall(r'^theorem ([A-Za-z0-9_]+)', text, re.M)]
        assert names == spec['theorem_names'][module]
        imports = re.findall(r'^public import ([A-Za-z0-9_.]+)\s*$', text, re.M)
        if any(dependency in failed or dependency in skipped for dependency in imports):
            skipped.append(module)
            continue
        progress('new_component_compile', current_module=module)
        code = run(['-DwarningAsError=true', '-o', module+'.olean', module+'.lean'], 'compile_'+module)
        if code:
            failed[module] = dict(exit_code=code, log=(ROOT / ('compile_'+module+'.log')).read_text()[-12000:])
            dump('failure.json', dict(failures=failed, skipped_modules=skipped))
            continue
        compiled.append(module)
    if failed or skipped:
        raise SystemExit(1)
    names = [name for values in spec['theorem_names'].values() for name in values]
    assert len(names) == len(set(names)) == spec['statement_count']
    imports = 'module\n'+''.join('public import '+m+'\n' for m in order)+'\n@[expose] public section\n'
    progress('all_types_and_axioms')
    for label, contents in [('PublicTypes', 'set_option format.width 140\n'+''.join('#check @'+n+'\n' for n in names)),
                            ('PublicAxioms', ''.join('#print axioms '+n+'\n' for n in names))]:
        text = imports+contents
        assert len(text.splitlines()) <= 10000
        (build / (label+'.lean')).write_text(text)
        assert run(['-DwarningAsError=true', label+'.lean'], label) == 0
    raw = (ROOT / 'PublicAxioms.log').read_text()
    for name in names:
        found = re.findall("'"+re.escape(name)+r"' (?:depends on axioms: \[([^]]*)\]|(does not depend on any axioms))", raw)
        assert len(found) == 1
        assert {a.strip() for a in found[0][0].split(',') if a.strip()} <= {'propext', 'Classical.choice', 'Quot.sound'}
    dump('component_pass.json', dict(status='passed_public_module_component_source_types_axioms_not_final_audit',
          compiled_modules=compiled, reused_modules=reused, statement_count=len(names), theorem_names=spec['theorem_names'],
          object_sha256={p.name: sha(p) for p in build.iterdir() if p.suffix in ['.olean', '.private', '.server']},
          lean_version=version.strip(), input_archive_sha256=transport['input_archive_sha256'],
          elapsed_seconds=time.monotonic()-started, budget=budget(), full_imported_kernel_invoked=False,
          new_accepted_proof_credit=0, whole_paper_verified=False))
    progress('complete', status='passed')
except BaseException as exc:
    progress('failed', status='failed', error=repr(exc))
    raise
