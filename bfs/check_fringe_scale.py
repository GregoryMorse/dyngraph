"""Untimed line-trace audit of the shipped fringe on the benchmark workloads.

No production source or recorded timing is changed. Separate primitive
counters observe the ORIGINAL fringe_at code and its nested functions.
This tests a deterministic structural charge, not expected hash-table time.
"""
from pathlib import Path
from collections import Counter
import argparse,csv,gc,gzip,hashlib,inspect,json,sys

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT),str(ROOT/'bfs')]
import bench_paper as bench
import bfs_inc,bfs_dec,lex_cert

SITES={
    'leaf_lookup':'node = cert.leaf[v]',
    'time_test':'while node.time > T:',
    'memo_contains':'if k in memo:',
    'memo_read':'node = memo[k]',
    'path_append':'path.append(node)',
    'parent_read':'node = node.parent',
    'memo_write':'memo[id(p)] = node',
    'group_lookup':'i = gidx.get(id(c))',
    'group_write':'gidx[id(c)] = len(groups)',
    'new_group_append':'groups.append([c, [v]])',
    'member_append':'groups[i][1].append(v)',
    'order_lookup':'add(bfs_revint[t])',
}

def node_audit(cert,T):
    stack=[cert.root];seen=set();later=events=0
    while stack:
        nd=stack.pop();assert id(nd) not in seen;seen.add(id(nd))
        later+=nd.time>T
        if nd.children:
            assert len(nd.children)==2
            l,r=nd.children
            assert l.parent is r.parent is nd and l.time==r.time>=nd.time
            events+=l.time>T
            stack.extend(nd.children)
    assert cert.root.time==0 and later==2*events
    return events,len(seen)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--config',help='One benchmark configuration for a development check')
    args=ap.parse_args();out=args.output.resolve();out.mkdir(parents=True,exist_ok=True)
    source_names=['graph.py','bfs/adjacency.py','bfs/bfs_tree.py','bfs/lex_cert.py','bfs/bfs_inc.py',
        'bfs/bfs_dec.py','bfs/bfs_lex.py','bfs/bench_paper.py','bfs/check_fringe_scale.py']
    hashes=lambda:{n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in source_names}
    before=hashes()
    text,start=inspect.getsourcelines(lex_cert.fringe_at)
    locations={}
    for name,code in SITES.items():
        found=[start+i for i,line in enumerate(text) if line.strip()==code]
        assert len(found)==1,(name,found);locations[found[0]]=name
    original=lex_cert.fringe_at;rows=[];context={};current_counts=None
    filename=original.__code__.co_filename
    def local_trace(frame,event,arg):
        if event=='line':
            key=locations.get(frame.f_lineno)
            if key:current_counts[key]+=1
        return local_trace
    def trace(frame,event,arg):
        if event=='call' and frame.f_code.co_filename==filename and frame.f_code.co_name in ('fringe_at','live_cell','add'):
            return local_trace
        return None
    def measured(cert,bi,br,T):
        nonlocal current_counts
        assert sys.gettrace() is None
        e,nodes=node_audit(cert,T)
        s=len(br)-T+len(cert.residue)
        prior=lex_cert.RESUME_STATS.get('fringe_nodes',0)
        current_counts=Counter()
        sys.settrace(trace)
        try:result=original(cert,bi,br,T)
        finally:sys.settrace(None)
        c=current_counts
        visits=lex_cert.RESUME_STATS.get('fringe_nodes',0)-prior
        assert c['leaf_lookup']==c['group_lookup']==s
        assert c['parent_read']==c['path_append']==c['memo_write']
        assert c['memo_contains']==c['parent_read']+c['memo_read']
        assert c['time_test']==visits==s+c['parent_read']
        assert c['new_group_append']==c['group_write']==len(result[0])
        assert c['new_group_append']+c['member_append']==s
        assert sum(len(group) for _,group in result[0])==s
        assert visits<=s+2*e and c['memo_read']<=s
        # Count dictionary/list/parent/time primitives at explicit source
        # sites; group_write also reads len(groups); member_append reads
        # groups[i] and [1]. New-group allocation is reported separately.
        primitives=sum(c.values())+c['group_write']+2*c['member_append']
        assert primitives<=12*s+10*e
        row=dict(context,T=T,s=s,e=e,certificate_nodes=nodes,groups=len(result[0]),
            visits=visits,visit_bound=s+2*e,primitives=primitives,
            primitive_bound=12*s+10*e,ratio=primitives/max(1,s+e),
            new_container_allocations=2*c['new_group_append']+s+3,**{k:c[k] for k in SITES})
        rows.append(row)
        return result
    meta=json.loads((ROOT/'bfs/paper_data5.json').read_text())
    configs=[args.config] if args.config else list(meta['families'])
    assert all(k in meta['families'] for k in configs)
    old_inc,old_dec=bfs_inc.fringe_at,bfs_dec.fringe_at
    bfs_inc.fringe_at=bfs_dec.fringe_at=measured
    config_summaries=[];operations=0
    try:
        for config in configs:
            fam,ns=config.rsplit('-n',1);n=int(ns);at=len(rows)
            for seed in meta['meta']['seeds']:
                rawfile=ROOT/'bfs/raw'/f'{config}-s{seed:02d}-dyn.json.gz'
                raw=json.loads(gzip.decompress(rawfile.read_bytes()))
                succ0,ops=bench.config_ops(fam,n,seed,meta['meta']['num_ops'])
                assert [k for k,_,_ in ops]==raw['kind']
                succ,pred,tree,bi,br,bl,cert=bench._fresh(succ0)
                for i,(kind,x,y) in enumerate(ops):
                    context.update(config=config,n=n,seed=seed,update=i,kind=kind,x=x,y=y)
                    assert bench.classify(kind,x,y,bi)==raw['inert'][i]
                    count_before=len(rows)
                    bench.mutate(kind,x,y,succ,pred)
                    lex_cert.RESUME_STATS={}
                    bench.maintain(kind,x,y,succ,pred,tree,bi,br,bl,cert)
                    stats=lex_cert.RESUME_STATS;lex_cert.RESUME_STATS=None
                    proxy=sum(stats.get(k,0) for k in ('pops','fringe_nodes','succ_scanned','pred_scanned','events_recorded'))
                    assert proxy==raw['W'][i],(context,proxy,raw['W'][i])
                    assert len(rows)-count_before==int(not raw['inert'][i])
                    operations+=1
                    if (i+1)%100==0:
                        bench._validate_state(succ,pred,tree,bi,br,bl,cert,f'fringe scale {context}')
                del succ,pred,tree,bi,br,bl,cert
                gc.collect()
            selected=rows[at:]
            summary=dict(config=config,n=n,updates=len(meta['meta']['seeds'])*meta['meta']['num_ops'],
                fringe_calls=len(selected),max_s=max(r['s'] for r in selected),max_e=max(r['e'] for r in selected),
                max_visit_ratio=max(r['visits']/max(1,r['s']+r['e']) for r in selected),
                max_primitive_ratio=max(r['ratio'] for r in selected))
            config_summaries.append(summary)
            with gzip.open(out/(config+'.json.gz'),'wt',encoding='utf-8') as f:json.dump(selected,f)
            print(json.dumps(summary),flush=True)
        if not args.config:
            raw=json.loads(gzip.decompress((ROOT/'bfs/raw/adversarial.json.gz').read_bytes()))
            n=raw['n'];at=len(rows)
            for run in raw.get('runs',[dict(repeat=0,recs=raw['recs'])]):
                repeat=run['repeat']
                succ,pred,tree,bi,br,bl,cert=bench._fresh(bench.fam_path(n,repeat))
                for i,record in enumerate(run['recs']):
                    kind=record['kind'];x,y=2,n;old_positions=dict(bi)
                    context.update(config='adversarial-path-n'+str(n),n=n,seed=repeat,update=i,kind=kind,x=x,y=y)
                    bench.mutate(kind,x,y,succ,pred);lex_cert.RESUME_STATS={}
                    bench.maintain(kind,x,y,succ,pred,tree,bi,br,bl,cert)
                    lex_cert.RESUME_STATS=None
                    assert sum(old_positions[v]!=bi.get(v) for v in old_positions)==record['P']
                    bench._validate_state(succ,pred,tree,bi,br,bl,cert,f'fringe scale adversarial {repeat}:{i}')
                    operations+=1
                del succ,pred,tree,bi,br,bl,cert
                gc.collect()
            selected=rows[at:]
            summary=dict(config='adversarial-path-n'+str(n),n=n,updates=len(raw['recs']),
                fringe_calls=len(selected),max_s=max(r['s'] for r in selected),max_e=max(r['e'] for r in selected),
                max_visit_ratio=max(r['visits']/max(1,r['s']+r['e']) for r in selected),
                max_primitive_ratio=max(r['ratio'] for r in selected))
            config_summaries.append(summary)
            with gzip.open(out/(summary['config']+'.json.gz'),'wt',encoding='utf-8') as f:json.dump(selected,f)
            print(json.dumps(summary),flush=True)
    finally:
        bfs_inc.fringe_at,bfs_dec.fringe_at=old_inc,old_dec
        lex_cert.RESUME_STATS=None;sys.settrace(None)
    assert hashes()==before
    result=dict(status='complete',scope='Untimed replay of existing benchmark workloads; no new timing measurements.',
        source_sha256=before,python=sys.version,operations=operations,fringe_calls=len(rows),configs=config_summaries,
        counter_sites=SITES,all_visit_bounds_passed=True,all_primitive_bounds_passed=True,
        all_existing_W_proxies_reproduced=True,
        limit='Selected primitive operations only; this is neither an asymptotic proof nor expected hash-table cost verification.')
    (out/'SUMMARY.json').write_text(json.dumps(result,indent=2)+'\n')
    with (out/'COUNTS.csv').open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    print(json.dumps({k:result[k] for k in ('status','operations','fringe_calls')}),flush=True)

if __name__=='__main__':main()
