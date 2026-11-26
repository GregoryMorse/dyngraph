"""Finite regression and restoration-helper checks; no universal/kernel claim."""
from pathlib import Path
import hashlib, importlib.util, json, sys
F = Path(__file__).resolve().parent.parent
R = F.parent.parent
sys.path[:0] = [str(R / 'lnf'), str(R)]
# The isolated pack omits cfg, used only by dfs standalone examples.
import types
if not (R / 'cfg.py').exists(): sys.modules['cfg'] = types.ModuleType('cfg')
path = F / 'corrected/uf_rejection_v1/lnf_inc_unionfind.py'
spec = importlib.util.spec_from_file_location('uf_rejection_v1', path)
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)

def observe(h):
    t = h.dfs_tree
    return {
        'succ': [(k, sorted(v)) for k,v in h.succ.items()],
        'pred': [(k, sorted(v)) for k,v in h.pred.items()],
        'parents': list(t.pred.items()), 'children': [(k,list(v)) for k,v in t.succ.items()],
        'roots': list(t.root_succ), 'intervals': [(k,list(v)) for k,v in h.dfs_int.items()],
        'reverse': list(h.dfs_revint.items()), 'lp': [(k, v.value, v.parent.value, v.rank) for k,v in h.lp.djs_forest.items()],
        'loopParents': list(h.loopParent.items()), 'types': list(h.looptype.items()),
        'counts': list(h.loopcounts), 'work': h.work, 'last_size': h.last_size,
        'objects': [id(h.dfs_tree),id(h.dfs_int),id(h.dfs_revint),id(h.lp),id(h.lp.djs_forest),id(h.loopParent),id(h.looptype),id(h.loopcounts),
                    id(t.succ),id(t.pred),id(t.root_succ)] +
                    [id(v) for v in t.succ.values()] + [id(v) for v in h.dfs_int.values()] + [id(v) for v in h.lp.djs_forest.values()],
        'graph_objects': [id(h.succ),id(h.pred)] + [id(v) for v in h.succ.values()] + [id(v) for v in h.pred.values()]
    }

def witness():
    h = m.UFHybridLNF(1, rebuild_factor=1000000)
    for n in [4,2,3,5]: h.add_node(n)
    for e in [(1,4),(4,2),(2,3),(1,5),(5,2),(1,2)]: assert h.insert_edge(*e, irreducible_is_error=False)
    return h

cases = []
for error in [False,True]:
    h = witness(); before = observe(h)
    try:
        result = h.insert_edge(3,5,irreducible_is_error=error)
        assert not error and result is False
    except ValueError as e:
        assert error and str(e) == 'Irreducible'
        result = 'ValueError(Irreducible)'
    assert observe(h) == before
    cases.append({'case':'five-vertex fallback rejection','error_mode':error,'return':result,'complete_observation_restored':True})

# Actual direct rejection, including a vertex registered by this call.
for fresh in [False,True]:
    for error in [False,True]:
        h = m.UFHybridLNF(1, rebuild_factor=1000000)
        for n in [2,3,5]: h.add_node(n)
        for e in [(1,2),(2,3),(3,2),(1,5)]: assert h.insert_edge(*e,irreducible_is_error=False)
        before = observe(h)
        try:
            result = h.insert_edge(6 if fresh else 5,3,irreducible_is_error=error)
            assert not error and result is False
        except ValueError as e:
            assert error and str(e) == 'Irreducible'
        assert observe(h) == before
        cases.append({'case':'direct rejection','fresh_source':fresh,'error_mode':error,'complete_observation_restored':True})

# Exercise saved links/ranks through actual path compression and lost live refs.
h = witness()
items = h.lp.djs_forest
items[2].parent = items[4]; items[4].parent = items[1]
before = observe(h); saved = m._snapshot_uf_insertion(h)
assert h.lp.find(2) == 1 and items[2].parent is items[1]
items[1].rank += 7
h._rebuild()
m._restore_uf_insertion(h,saved)
assert observe(h) == before
cases.append({'case':'helper restores path-compressed old links, ranks and replaced DFS/UF refs','complete_observation_restored':True})

# Fresh self insertion previously registered the same vertex twice.
h = m.UFHybridLNF(1, rebuild_factor=1000000)
assert h.insert_edge(6,6,irreducible_is_error=False)
assert h.dfs_tree.root_succ.count(6) == 1
cases.append({'case':'fresh self insertion registers once','passed':True})
value = {'scope':'eight finite checks of prepared version; general source/kernel restoration and totality remain open',
         'python':sys.version,'cgroup':Path('/proc/self/cgroup').read_text().strip(),
         'corrected_source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'cases':cases,
         'diagnostic_counters_excluded_from_semantic_snapshot': ['rebuilds','fast_path_ops','fallback_ops','rejected_ops']}
output = F / 'UF_REJECTION_CORRECTION_CHECK.json'
output.write_text(json.dumps(value,indent=2)+'\n')
print('Prepared correction: all',len(cases),'finite checks passed.')
