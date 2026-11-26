"""Isolated .111 bootstrap; never writes to another project's dependencies."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import resource
import subprocess
import zipfile
import re
import shutil
import time

ROOT = Path(__file__).resolve().parent
TOOL = Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0-rc3'
SHARED = Path.home()/'n56-proof-work/project-4.35.0-rc3/.lake/packages'


def sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda:stream.read(1024*1024),b''):
            digest.update(block)
    return digest.hexdigest()


def limits():
    group = next(line.split('::',1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
    folder = Path('/sys/fs/cgroup')/group.lstrip('/')
    values = {name:(folder/name).read_text().strip() for name in ('memory.max','memory.swap.max','pids.max')}
    assert 0<int(values['memory.max'])<=8*1024**3 and values['memory.swap.max']=='0'
    assert 0<int(values['pids.max'])<=64
    resource.setrlimit(resource.RLIMIT_STACK,(1024**3,1024**3))
    resource.setrlimit(resource.RLIMIT_FSIZE,(1024**3,1024**3))
    return values


def prepare():
    report = dict(success=False,limits=limits(),compiler=subprocess.check_output([str(TOOL/'bin/lean'),'--version'],text=True).strip())
    assert '470d5ce1400764999581fd26d5d72b00d990b0f4' in report['compiler']
    archive = ROOT/'enum-source.zip'
    assert sha(archive)=='0c2f5adce20e1337a2e23d8318b919118999d999c3e4268ebfa8c042b067304b'
    source = ROOT/'source'
    source.mkdir(exist_ok=True)
    with zipfile.ZipFile(archive) as package:
        assert all(name.startswith('rfge_supplement/') and '..' not in Path(name).parts for name in package.namelist())
        package.extractall(source)
    project = source/'rfge_supplement/rfg_enum/formal'
    lock = json.loads((project/'lake-manifest.json').read_text())
    packages = ROOT/'dependencies'
    packages.mkdir(exist_ok=True)
    entries = []
    for entry in lock['packages']:
        original = SHARED/entry['name']
        actual = subprocess.check_output(['git','-C',str(original),'rev-parse','HEAD'],text=True).strip()
        assert actual==entry['rev'],(entry['name'],actual,entry['rev'])
        destination = packages/entry['name']
        if not destination.exists():
            subprocess.run(['cp','-a','--reflink=auto',str(original),str(destination)],check=True,timeout=240)
        assert subprocess.check_output(['git','-C',str(destination),'rev-parse','HEAD'],text=True).strip()==entry['rev']
        entries.append(dict(name=entry['name'],scope=entry.get('scope',''),type='path',dir=str(destination),
            inherited=entry['inherited'],configFile=entry['configFile'],manifestFile=entry['manifestFile']))
    override = ROOT/'pinned-local-dependencies.json'
    override.write_text(json.dumps(dict(version=lock['version'],packages=entries),indent=2)+'\n')
    # Read the installed primary source, not an assumed scheduling flag.
    scheduler = []
    for path in (TOOL/'src/lean/lake/Lake').rglob('*.lean'):
        for number,line in enumerate(path.read_text().splitlines(),1):
            if any(token in line for token in ('LAKE_JOBS','maxJobs','numJobs','getNumThreads','setNumThreads')):
                scheduler.append(dict(file=str(path.relative_to(TOOL)),line=number,text=line.strip()))
    report.update(success=True,source_zip_sha256=sha(archive),project=str(project),
        dependencies={entry['name']:entry['rev'] for entry in lock['packages']},
        dependency_source_copies_private_to_this_task=True,public_lock_unchanged=True,
        scheduler_source=scheduler,proof_compilation_started=False)
    (ROOT/'BOOTSTRAP_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2),flush=True)


def build():
    quotas = limits()
    bootstrap = json.loads((ROOT/'BOOTSTRAP_REPORT.json').read_text())
    assert bootstrap['success'] is True
    project = Path(bootstrap['project'])
    # The unchanged native Audit writes its receipt here. A clean checkout
    # has no .lake tree yet; this is an output directory, not proof input.
    (project/'.lake/publication-port').mkdir(parents=True,exist_ok=True)
    original_config = (project/'lakefile.toml').read_bytes()
    # The public Lake configuration and lock are not rewritten. A private,
    # Byte-identical Lake executable sees one compiler with four bounded workers.
    guarded = ROOT/'serial-toolchain'
    guarded.mkdir(exist_ok=True)
    (guarded/'bin').mkdir(exist_ok=True)
    for directory in ('lib','include','share','src'):
        if (TOOL/directory).exists() and not (guarded/directory).exists():
            (guarded/directory).symlink_to(TOOL/directory,target_is_directory=True)
    for executable in (TOOL/'bin').iterdir():
        if executable.name in ('lean','lake') or not executable.is_file():
            continue
        destination = guarded/'bin'/executable.name
        if not destination.exists():
            destination.symlink_to(executable)
    shutil.copyfile(TOOL/'bin/lake',guarded/'bin/lake')
    (guarded/'bin/lake').chmod(0o755)
    assert sha(guarded/'bin/lake')==sha(TOOL/'bin/lake')
    shutil.copyfile(ROOT/'serial_lean.sh',guarded/'bin/lean')
    (guarded/'bin/lean').chmod(0o755)
    env = dict(os.environ, RFG_REAL_LEAN=str(TOOL/'bin/lean'),
        RFG_LEAN_LOCK=str(ROOT/'one-compiler.lock'), LEAN_SYSROOT=str(guarded),
        MATHLIB_NO_CACHE_ON_UPDATE='1')
    env['PATH'] = str(guarded/'bin')+':'+env.get('PATH','')
    modules = {}
    for block in original_config.decode().split('[[lean_lib]]')[1:]:
        folder = re.search(r'(?m)^srcDir = "([^"]+)"',block)
        directory = project/(folder[1] if folder else '.')
        roots = re.search(r'(?ms)^roots = \[(.*?)^\]',block)
        assert roots, block[:80]
        for name in re.findall(r'"([^"]+)"',roots[1]):
            path = directory/(name.replace('.','/')+'.lean')
            assert path.is_file(), (name,path)
            assert name not in modules, ('Duplicate Lake module',name)
            modules[name]=path
    order, visited = [], set()
    def visit(name,stack):
        assert name not in stack, ('Import cycle',name)
        if name in visited:
            return
        imports = re.findall(r'(?m)^(?:public |meta |public meta )?import(?: all)? ([^\n]+)',
            modules[name].read_text())
        for line in imports:
            for imported in line.split('--',1)[0].split():
                if imported in modules:
                    visit(imported,stack|{name})
        visited.add(name)
        order.append(name)
    for name in sorted(modules):
        visit(name,set())
    receipt = ROOT/'FRESH_LAKE_MODULES.jsonl'
    passed = {}
    if receipt.exists():
        for line in receipt.read_text().splitlines():
            row=json.loads(line)
            if row['exit_code']==0:
                passed[row['module']]=row['source_sha256']
    state = dict(success=False,limits=quotas,total_modules=len(order),completed=0,
        fresh_enumeration_build=True,dependencies_prebuilt_at_exact_pins=True,
        public_Lake_config_sha256=hashlib.sha256(original_config).hexdigest(),
        public_lock_sha256=sha(project/'lake-manifest.json'),source_mutation=False,
        serial_resource_launcher_sha256=sha(ROOT/'serial_lean.sh'),
        pinned_Lake_binary_sha256=sha(TOOL/'bin/lake'),started=time.time())
    target = ROOT/'FRESH_LAKE_BUILD_REPORT.json'
    log = ROOT/'fresh-current-module.log'
    try:
        for index,name in enumerate(order):
            digest=sha(modules[name])
            if passed.get(name)==digest:
                state['completed']=index+1
                continue
            command=[str(guarded/'bin/lake'),'--dir='+str(project),
                '--packages='+str(ROOT/'pinned-local-dependencies.json'),'--no-cache',
                'build','+'+name+':olean']
            state.update(completed=index,current_module=name,phase='compiling')
            target.write_text(json.dumps(state,indent=2)+'\n')
            start=time.monotonic()
            with log.open('w') as stream:
                done=subprocess.run(command,cwd=project,env=env,stdout=stream,
                    stderr=subprocess.STDOUT,timeout=900)
            assert sha(modules[name])==digest and (project/'lakefile.toml').read_bytes()==original_config
            row=dict(module=name,source_sha256=digest,exit_code=done.returncode,
                seconds=round(time.monotonic()-start,2),
                serial_resource_launcher_sha256=sha(ROOT/'serial_lean.sh'))
            with receipt.open('a') as stream:
                stream.write(json.dumps(row)+'\n')
            state.update(completed=index+(done.returncode==0),current_module=name,
                phase='passed' if done.returncode==0 else 'failed')
            target.write_text(json.dumps(state,indent=2)+'\n')
            if done.returncode:
                state['failure_tail']=log.read_text(errors='replace')[-7000:]
                raise RuntimeError(row)
            if (index+1)%25==0:
                print(str(index+1)+'/'+str(len(order))+' '+name,flush=True)
        state['success']=True
    finally:
        state['finished']=time.time()
        group=next(line.split('::',1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines()
                   if line.startswith('0::'))
        state['memory_peak_bytes']=int((Path('/sys/fs/cgroup')/group.lstrip('/')/'memory.peak').read_text())
        target.write_text(json.dumps(state,indent=2)+'\n')
    print(json.dumps(state,indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=['prepare','build'])
    args=parser.parse_args()
    (prepare if args.action=='prepare' else build)()
