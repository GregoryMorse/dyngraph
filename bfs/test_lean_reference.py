"""Compare the executable proved Lean update with the actual Python maintainer.

Uses the existing all-valid-order n=2..4 boundary suite, adding a live Lean
cut/correct/resume and parent-map comparison after every update. Decode the
actual old stored tree. Independently validate the complete order COMPUTED by
Lean, its reachable-set coverage, certificate and BFS parents. Inert cases use
the proved static search for the independently computed order.
This is differential testing, not a formal Python refinement proof.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import shutil

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT),str(ROOT/'bfs')]
import test_boundary_model as boundary
import bfs_inc
import bfs_dec
import lex_cert


def snapshot(node):
    if not node.children:
        return ['cell',sorted(node.members)]
    left,right=node.children
    tag='root' if left.side=='rootsplit' else left.side
    assert tag in ('root','hit','pop'),tag
    return [tag,0 if tag=='root' else left.pivot,left.time,list(node.members),snapshot(left),snapshot(right)]


def indexed_nodes(root):
    """Dense ghost names for existing pointers; independently read birth/parent."""
    rows, handles = [], {}
    def visit(node, parent):
        index = len(rows)+1
        handles[id(node)] = index
        assert (node.parent is None) if parent == 0 else handles[id(node.parent)] == parent
        rows.append([index, parent, node.time])
        for child in node.children:
            visit(child, index)
    visit(root, 0)
    return rows, handles


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',default='lean')
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    output=args.output.resolve();output.parent.mkdir(parents=True,exist_ok=True)
    formal=ROOT/'bfs/formal'
    sys.path.insert(0,str(formal))
    import check
    check.require_memory_budget()
    files=['graph.py', 'bfs/adjacency.py','bfs/bfs_tree.py','bfs/lex_cert.py','bfs/bfs_lex.py',
        'bfs/bfs_inc.py','bfs/bfs_dec.py','bfs/test_boundary_model.py','bfs/test_lean_reference.py',
        'bfs/formal/ReferenceMain.lean','bfs/formal/lean-toolchain','bfs/formal/check.py']
    files += ['bfs/formal/'+m+'.lean' for m in check.MODULES]
    hashes=lambda:{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in files}
    start=hashes()
    build=Path(tempfile.mkdtemp(prefix='.lean_reference_',dir=output.parent)).resolve()
    assert build.is_relative_to(output.parent)
    env=dict(os.environ,LEAN_PATH=str(build))
    process=None
    try:
        shutil.copy2(formal/'lean-toolchain',build/'lean-toolchain')
        version=subprocess.check_output(check.lean_command(args.lean,'--version'),cwd=build,env=env,text=True).strip()
        assert 'version 4.35.0-rc3,' in version,version
        for m in check.MODULES+['ReferenceMain']:
            shutil.copy2(formal/(m+'.lean'),build/(m+'.lean'))
            p=subprocess.run(check.lean_command(args.lean,'-DwarningAsError=true','-o',m+'.olean',m+'.lean'),
                cwd=build,env=env,capture_output=True,encoding='utf-8')
            assert p.returncode==0,p.stdout+p.stderr
        stderr=build/'driver_stderr.log'
        err=stderr.open('w',encoding='utf-8')
        process=subprocess.Popen(check.lean_command(args.lean,'--run','ReferenceMain.lean'),cwd=build,env=env,
            stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=err,text=True,encoding='utf-8',bufsize=1,
            creationflags=subprocess.CREATE_NO_WINDOW if os.name=='nt' else 0)
        counts=Counter()
        def wrap(original,insertion):
            def apply(succ,pred,tree,bi,br,bl,cert,x,y):
                old_order=[br[i] for i in range(1,len(br)+1)]
                inert=x==y or x not in bi or (y in bi and bi[x]>bi[y])
                request=dict(n=len(succ),oldArcs=[(u,v) for u in sorted(succ) for v in sorted(succ[u])],
                    oldOrder=old_order,oldParents=[[v,tree.pred[v]] for v in old_order if v!=1],
                    oldPositions=[[v,bi[v]] for v in old_order],
                    oldTree=snapshot(cert.root),insertion=insertion,x=x,y=y,boundary=0 if inert else bi[x])
                cut = request['boundary']
                request['fringeInput'] = old_order[cut:] + list(cert.residue)
                expected_nodes, handles = indexed_nodes(cert.root)
                expected_input = [[v,handles[id(cert.leaf[v])]] for v in request['fringeInput']]
                saved_stats = lex_cert.RESUME_STATS
                lex_cert.RESUME_STATS = {}
                try:
                    actual_groups,_ = lex_cert.fringe_at(cert,bi,br,cut)
                    expected_visits = lex_cert.RESUME_STATS.get('fringe_nodes',0)
                finally:
                    lex_cert.RESUME_STATS = saved_stats
                expected_groups = [[handles[id(c)],list(members)] for c,members in actual_groups]
                value=original(succ,pred,tree,bi,br,bl,cert,x,y)
                request['newOrder']=[br[i] for i in range(1,len(br)+1)]
                process.stdin.write(json.dumps(request,separators=(',',':'))+'\n');process.stdin.flush()
                line=process.stdout.readline()
                assert line,stderr.read_text(encoding='utf-8')
                result=json.loads(line)
                assert result['indexedNodes']==expected_nodes,(request,result,expected_nodes)
                assert result['fringeInput']==expected_input,(request,result,expected_input)
                assert sorted(result['liveLeaves'])==sorted(expected_input),(request,result,expected_input)
                assert result['fringeGroups']==expected_groups,(request,result,expected_groups)
                assert result['programGroups']==expected_groups,(request,result,expected_groups)
                assert result['fringeVisits']==expected_visits,(request,result,expected_visits)
                expected_labels = sorted([v,k] for k,group in expected_groups for v in group)
                assert sorted(result['cutLabels'])==expected_labels,(request,result,expected_labels)
                post_cut_nodes = sum(born>cut for _,_,born in expected_nodes)
                assert expected_visits <= len(expected_input)+post_cut_nodes
                assert result['programCharge'] <= 16*len(expected_input)+4*post_cut_nodes
                counts['stored_program_comparisons'] += 1
                counts['stored_program_charge'] += result['programCharge']
                counts['fringe_comparisons'] += 1
                counts['fringe_visits'] += expected_visits
                counts['fringe_input_vertices'] += len(expected_input)
                counts['fringe_residue_vertices'] += len(request['fringeInput'])-len(old_order[cut:])
                expected=snapshot(cert.root)
                assert result['oldCanonical']==result['stored']==request['oldTree'],(request,result)
                assert result['repaired']==result['fresh']==expected,(request,result,expected)
                expected_parents=sorted([v,tree.pred[v]] for v in request['newOrder'] if v!=1)
                assert sorted(result['parentsForPythonOrder'])==expected_parents,(request,result,expected_parents)
                computed=result['computedOrder']
                assert result['composedMatchesReference'],(request,result)
                assert result['composedOrder']==computed,(request,result)
                assert result['composedTree']==result['computedTree'],(request,result)
                assert result['composedParents']==result['computedParents'],(request,result)
                counts['cell_composition_updates']+=int(not inert)
                if not inert:
                    indexed_order = result['indexedOrder']
                    assert indexed_order and indexed_order[0] == 1
                    assert len(indexed_order) == len(set(indexed_order))
                    assert indexed_order[:cut] == old_order[:cut], (request,result)
                    assert set(indexed_order) == boundary.reachable(succ), (request,result)
                    boundary.reference_prefix(succ,indexed_order)
                    remaining = set(succ) - set(old_order[:cut])
                    bound = (40*sum(len(succ[v]) for v in remaining)
                             + 2*sum(len(pred[v]) for v in remaining)
                             + 41*len(remaining) + 6)
                    assert result['indexedCharge'] <= bound, (request,result,bound)
                    for v,owner in result['indexedOwners']:
                        assert (owner is None) == (v in indexed_order), (request,result,v)
                    counts['indexed_continuation_updates'] += 1
                    counts['indexed_continuation_charge'] += result['indexedCharge']
                    counts['indexed_continuation_bound'] += bound
                    counts['indexed_order_differs_from_reference'] += indexed_order != computed
                    counts['indexed_order_differs_from_python'] += indexed_order != request['newOrder']
                else:
                    assert result['indexedOrder'] is None and result['indexedCharge'] is None
                assert computed and computed[0]==1 and len(computed)==len(set(computed))
                assert set(computed)==boundary.reachable(succ),(request,result)
                boundary.reference_prefix(succ,computed)
                ccert,ctree,cbi,cbr,cbl=boundary.build_certificate(1,succ,pred,order=computed)
                assert result['computedTree']==result['computedFresh']==snapshot(ccert.root),(request,result)
                assert sorted(result['computedParents'])==sorted([v,ctree.pred[v]] for v in computed if v!=1)
                counts['computed_complete_orders']+=1
                counts['computed_order_differs_from_python']+=computed!=request['newOrder']
                counts['parent_map_comparisons']+=1
                counts['updates']+=1;counts['inert' if inert else 'corrected_boundaries']+=1
                counts['insertions' if insertion else 'deletions']+=1
                return value
            return apply
        old_add,old_del=bfs_inc._apply_addition,bfs_dec._apply_removal
        bfs_inc._apply_addition=wrap(old_add,True)
        bfs_dec._apply_removal=wrap(old_del,False)
        saved=sys.argv
        sys.argv=[saved[0]]
        try:boundary.main()
        finally:
            sys.argv=saved;bfs_inc._apply_addition=old_add;bfs_dec._apply_removal=old_del
        process.stdin.close()
        assert process.wait()==0
        err.close()
        assert stderr.read_text()==''
        assert counts['updates']==94184 and counts['corrected_boundaries']==45156,counts
        assert counts['cell_composition_updates']==45156,counts
        assert counts['indexed_continuation_updates']==45156,counts
        assert hashes()==start,'source changed during differential run'
        result=dict(status='complete',lean_version=version,source_sha256=start,counts=dict(counts),
            composition_comparison='For all 45,156 non-inert updates, execute CellUpdate using the actual '
                'stored history and old suffix. Compare its complete order, exact unsorted Lean history, '
                'and parent values on the registered universe with VerifiedUpdate. Inert cases do not '
                'execute CellUpdate and are excluded from this count. No efficient whole-update claim.',
            indexed_comparison='For all 45,156 non-inert updates, execute IndexedUpdate from the actual '
                'decoded old certificate, old suffix and old Python position map, with updated adjacency lists. '
                'Independently check its computed order for prefix preservation, no duplicates, exact '
                'reachability and legal replay; check final owner presence and the selected seeding/continuation '
                'charge against 40D_out+2D_in+41s+6. The adapter constructs adjacency and handle/metadata '
                'views using scans; no full-update runtime, certificate mutation or Python heap refinement '
                'is verified by this comparison. Different within-cell tie choices are permitted.',
            comparison='Actual stored Python tree decoded to Lean; cut/correct/resume and functional parent map '
                'equal Python maintenance for its order. Independently computed Lean complete orders checked '
                'for exact reachability, legal replay, fresh certificate and BFS parents. All labelled '
                'loopless graphs and valid initial orders at n=2..4, root 1; leaf members sorted.',
            fringe_comparison='Before each update, compare every stored parent/birth field, actual leaf handles, '
                'unpopped input coverage, exact ordered groups, cut member labels and the actual Python '
                'fringe_nodes counter with Lean. Also compare the stored-access program output and check '
                'its deterministic charge bound. This charge is a separate model from the scale tracer. '
                'Boundary is the changed tail, or zero for inert updates.',
            limitation='Finite differential tests; no formal implementation refinement proof.')
        output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print(json.dumps(dict(status='complete',lean_reference=dict(counts)),indent=2),flush=True)
    finally:
        if process is not None and process.poll() is None:
            process.terminate();process.wait()
        assert build.is_relative_to(output.parent) and build.name.startswith('.lean_reference_')
        shutil.rmtree(build)


if __name__=='__main__':main()
