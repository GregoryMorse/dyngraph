"""Direct certificate-map checks against shipped Python certificates.

Node handles are renamed bijectively; map values are read from the actual
Python objects. This checks semantics and the Lean counter, not Python
latency, the parser, or an implementation refinement theorem.
"""
from pathlib import Path
from collections import Counter
import argparse, copy, hashlib, json, os, shutil, subprocess, sys, tempfile, time

root=next(p for p in Path(__file__).resolve().parents if (p/'bfs/formal/lean-toolchain').is_file())
formal=root/'bfs/formal'
sys.path[:0]=[str(root),str(root/'bfs'),str(root/'bfs/formal')]
from lex_cert import build_certificate
from test_lean_stored import campaign
import check

lean='C:/Users/Gregory/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean.exe'


def supplied(n,arcs):
    succ={v:set() for v in range(1,n+1)}
    for u,v in arcs:succ[u].add(v)
    cert,_,positions,reverse,_=build_certificate(1,succ)
    order=[reverse[i] for i in range(1,len(reverse)+1)]
    handles={}
    def encode(node):
        assert id(node) not in handles
        i=len(handles)+1;handles[id(node)]=i
        if not node.children:
            members=list(node.members)
            if len(members)==1 and members[0] in positions:
                v=members[0]
                return ['done',i,v,positions[v]]
            return ['cell',i,members]
        left,right=node.children
        kind='root' if left.side=='rootsplit' else left.side
        assert kind in ('root','pop','hit'),kind
        return [kind,i,0 if kind=='root' else left.pivot,left.time,list(node.members),encode(left),encode(right)]
    tree=encode(cert.root)
    leaf=[[v,handles[id(node)]] for v,node in cert.leaf.items()]
    rest=[[v,None if node is None else handles[id(node)]] for v,node in cert.pop_rest.items()]
    return dict(n=n,root=1,order=order,rows=[[v,list(row)] for v,row in succ.items()],
                tree=tree,leaf=leaf,rest=rest,residue=list(cert.residue))

def variants(base):
    yield 'original',base,True
    for key in ('leaf','rest'):
        assert base[key]
        q=copy.deepcopy(base);q[key]=q[key][1:]
        yield key+'_missing',q,False
        q=copy.deepcopy(base);q[key].append(copy.deepcopy(q[key][0]))
        yield key+'_duplicate',q,False
        q=copy.deepcopy(base);q[key].append([base['n']+1,None if key=='rest' else 999999])
        yield key+'_extra',q,False
        q=copy.deepcopy(base);q[key][0][1]=999999
        yield key+'_wrong_target',q,False
    q=copy.deepcopy(base);q['tree'][1]=0
    yield 'null_identity',q,False
    if base['tree'][0] not in ('cell','done'):
        q=copy.deepcopy(base);q['tree'][5][1]=q['tree'][1]
        yield 'duplicate_identity',q,False
    q=copy.deepcopy(base);q['residue'].append(base['root'])
    yield 'residue_extra_selected',q,False
    if base['residue']:
        q=copy.deepcopy(base);q['residue']=q['residue'][1:]
        yield 'residue_missing',q,False
        q=copy.deepcopy(base);q['residue'].append(q['residue'][0])
        yield 'residue_duplicate',q,False
    q=copy.deepcopy(base)
    cursor=q['tree']
    while cursor[0] not in ('cell','done'):cursor=cursor[5]
    assert cursor[0]=='done'
    cursor[3]+=1
    yield 'selected_time_wrong',q,False

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',default=lean)
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--dev-build',type=Path,help='Reused development objects, not a fresh build.')
    ap.add_argument('--dependency-path',type=Path,action='append',default=[])
    args=ap.parse_args()
    check.require_memory_budget()
    started=time.monotonic()
    target=args.output.resolve();target.parent.mkdir(parents=True,exist_ok=True)
    build=args.dev_build.resolve() if args.dev_build else Path(tempfile.mkdtemp(prefix='.lean_candidate_',dir=target.parent)).resolve()
    assert build.is_relative_to(root)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(build),*[str(p.resolve()) for p in args.dependency_path]]))
    version=subprocess.check_output(check.lean_command(args.lean,'--version'),cwd=build,env=env,text=True).strip()
    assert 'version 4.35.0-rc3,' in version,version
    assert (formal/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0-rc3'
    paths=[root/'graph.py',root/'bfs/adjacency.py',root/'bfs/bfs_tree.py',root/'bfs/bfs_inc.py',root/'bfs/bfs_dec.py',root/'bfs/lex_cert.py',root/'bfs/test_lean_stored.py',Path(__file__)]
    paths += [formal/(m+'.lean') for m in check.MODULES]
    if args.dev_build:
        paths += list(build.glob('Candidate*.lean'))+[build/'RawMapCheck.lean']
    else:
        paths += [formal/'CandidateMain.lean']
    hashes=lambda:{str(p.relative_to(root)).replace('\\','/'):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    before=hashes()
    if not args.dev_build:
        shutil.copy2(formal/'lean-toolchain',build/'lean-toolchain')
        for m in check.MODULES+['CandidateMain']:
            shutil.copy2(formal/(m+'.lean'),build/(m+'.lean'))
            result=subprocess.run(check.lean_command(args.lean,'-DwarningAsError=true','-o',m+'.olean',m+'.lean'),cwd=build,env=env,capture_output=True,text=True,encoding='utf-8')
            assert result.returncode==0,result.stdout+result.stderr
            print('Compiled '+m,flush=True)
    counts=Counter();configs=Counter();total_charge=0;total_bound=0;max_ratio=0.0
    proc=subprocess.Popen(check.lean_command(args.lean,'-DwarningAsError=true','--run','CandidateMain.lean'),
                          cwd=build,env=env,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE,text=True,encoding='utf-8')
    try:
        for config,n,arcs in campaign(4,64):
            base=supplied(n,arcs)
            configs[config]+=1
            for label,request,accepted in variants(base):
                proc.stdin.write(json.dumps(request,separators=(',',':'))+'\n');proc.stdin.flush()
                line=proc.stdout.readline()
                assert line,(config,label,proc.poll(),proc.stderr.read())
                result=json.loads(line)
                assert result['accepted']==accepted,(config,n,arcs,label,request,result)
                assert 0<=result['charge']<=result['bound'],(config,label,result)
                counts[label]+=1;total_charge+=result['charge'];total_bound+=result['bound']
                max_ratio=max(max_ratio,result['charge']/result['bound'])
        proc.stdin.close();code=proc.wait(timeout=120)
        stderr=proc.stderr.read();assert code==0 and not stderr,(code,stderr)
    finally:
        if proc.poll() is None:proc.kill();proc.wait()
    assert hashes()==before
    report=dict(status='complete',primary_registered=not args.dev_build,whole_paper_verified=False,
                lean_pin='leanprover/lean4:v4.35.0-rc3',graphs=sum(configs.values()),
                requests=sum(counts.values()),counts=dict(counts),configurations=dict(configs),
                selected_charge=total_charge,selected_bound=total_bound,max_selected_ratio=max_ratio,
                direct_python_tree_maps_and_residue=True,bijective_handle_renaming=True,
                original_single_order_per_graph=True,arbitrary_sequences_tested=False,
                physical_runtime_measured=False,parser_formally_verified=False,
                fresh_source_build=not args.dev_build,lean_version=version,source_sha256=before,elapsed_seconds=time.monotonic()-started)
    target.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k not in ('source_sha256','configurations')}),flush=True)

if __name__=='__main__':main()
