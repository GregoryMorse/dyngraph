"""Check every repository Lean source, including unused/generated/witness files.

This enforces the 10,000-physical-line rule only. A pass is not full Palomar
eligibility, module-header validation, compilation or proof verification.
Git mode works in sparse checkouts and checks the immutable commit's blobs.
"""
from __future__ import annotations
import argparse
import json
import os
from pathlib import Path, PurePosixPath
import subprocess

ROOT=Path(__file__).resolve().parents[1]
LIMIT=10000
def relevant(name):
    return name.endswith('.lean') and not ({'.git','.lake'} & set(PurePosixPath(name).parts))
def physical_lines(data):
    return len(data.splitlines())
def git(*arguments):
    return subprocess.check_output(['git','-c',f'safe.directory={ROOT.as_posix()}',
        '-C',str(ROOT),*arguments])
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ref',default='HEAD')
    parser.add_argument('--worktree',action='store_true')
    parser.add_argument('--report',type=Path)
    parser.add_argument('--prefetch-from',metavar='REMOTE',
                        help='Fetch the required Lean blobs in one batch in a partial clone')
    args=parser.parse_args()
    if args.worktree and args.prefetch_from:
        parser.error('--prefetch-from requires commit mode')
    rows=[]
    checked=0
    if args.worktree:
        names=set(git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0'))
        for name in sorted(filter(relevant,names)):
            path=ROOT/name
            if path.is_symlink() or not path.is_file():
                rows.append(dict(path=name,error='Missing or symbolic-link Lean source'))
                continue
            count=physical_lines(path.read_bytes())
            checked+=1
            if count>LIMIT:
                rows.append(dict(path=name,lines=count))
        commit=None
    else:
        commit=git('rev-parse','--verify',args.ref+'^{commit}').decode().strip()
        objects=[]
        for record in git('ls-tree','-r','-z',commit).split(b'\0'):
            if not record:
                continue
            metadata,name=record.split(b'\t',1)
            name=name.decode()
            if relevant(name):
                mode,kind,oid=metadata.decode().split()
                if mode=='120000' or kind!='blob':
                    rows.append(dict(path=name,error='Non-regular Lean source'))
                else:
                    objects.append((oid,name))
        batch_env = os.environ.copy()
        if args.prefetch_from and objects:
            oids = dict.fromkeys(oid for oid, _ in objects)
            subprocess.run(['git', '-c', f'safe.directory={ROOT.as_posix()}',
                '-c', 'fetch.negotiationAlgorithm=noop', '-C', str(ROOT), 'fetch',
                '--no-tags', '--no-write-fetch-head', '--recurse-submodules=no',
                '--filter=blob:none', '--stdin', '--', args.prefetch_from],
                input=('\n'.join(oids) + '\n').encode('ascii'), check=True)
            batch_env['GIT_NO_LAZY_FETCH'] = '1'
        with subprocess.Popen(['git','-c',f'safe.directory={ROOT.as_posix()}',
                '-C',str(ROOT),'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                env=batch_env) as batch:
            try:
                for oid,name in objects:
                    batch.stdin.write((oid+'\n').encode()); batch.stdin.flush()
                    actual,kind,size=batch.stdout.readline().decode().split()
                    assert actual==oid and kind=='blob'
                    data=batch.stdout.read(int(size))
                    assert len(data)==int(size) and batch.stdout.read(1)==b'\n'
                    checked+=1
                    count=physical_lines(data)
                    if count>LIMIT:
                        rows.append(dict(path=name,lines=count))
            finally:
                batch.stdin.close()
                assert batch.wait(timeout=30)==0
    report=dict(lean_source_limit_pass=not rows,maximum_lines=LIMIT,checked_sources=checked,
        mode='worktree' if args.worktree else 'git_commit',commit=commit,violations=rows,
        other_palomar_gates_not_checked=True)
    if args.report:
        args.report.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,indent=2))
    return 1 if rows else 0
if __name__=='__main__':
    raise SystemExit(main())
