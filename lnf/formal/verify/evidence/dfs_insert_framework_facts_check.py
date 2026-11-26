import sys, random, copy, re
sys.path.insert(0, r'D:\Source\Repos\dyngraph')
import dfs, graph
src = open(r'D:\Source\Repos\dyngraph\dfs.py').read()
# capture final ci by patching: wrap function to expose ci via closure trick
def run_ins(succ, tree, di, dr, x, y):
    # replicate setup to read ci final: reimplement by exec with modification
    code = src
    code = code.replace("  insHybridDFS(r, y, ts)\n", "  insHybridDFS(r, y, ts)\n  global LAST_CI; LAST_CI = list(ci)\n")
    ns = {}
    exec(compile(code, 'dfs_mod', 'exec'), ns)
    ns['do_inc_add_edge_dfs'](succ, tree, di, dr, x, y)
    return ns.get('LAST_CI')
def inwin(I, v, c0, c1):
    return (c0 <= I[v][0] <= c1) or (c0 <= I[v][1] <= c1)
def trial(n, seed, steps):
    random.seed(seed)
    succ = {}; tree, di, dr = dfs.init_dfs()
    for v in range(1, n+1):
        succ[v] = set(); dfs.add_node_dfs(tree, di, dr, v)
    cnt = 0
    for s in range(steps):
        x, y = random.randint(1, n), random.randint(1, n)
        if y in succ[x]: continue
        succ[x].add(y)
        old = {v: list(di[v]) for v in di}
        if not old[x][1] <= old[y][0]:
            dfs.do_inc_add_edge_dfs(succ, tree, di, dr, x, y); continue
        c0 = old[x][1]
        ci = run_ins(succ, tree, di, dr, x, y)
        c1 = ci[1]
        cnt += 1
        V = [v for v in range(1, n+1)]
        for v in V:
            if not inwin(old, v, c0, c1):
                if di[v] != old[v]: return ('outside changed', n, seed, s, v)
            if inwin(di, v, c0, c1) != inwin(old, v, c0, c1): return ('window set', n, seed, s, v)
            if old[v][0] < c0 and di[v][0] != old[v][0]: return ('early pre', n, seed, s, v)
        for u in V:
            for v in succ[u]:
                fcnew = di[u][1] < di[v][0]
                fcold = old[u][1] < old[v][0] if not (u == x and v == y) else True
                if inwin(old, u, c0, c1) and inwin(old, v, c0, c1) and fcnew: return ('inside', n, seed, s, u, v)
                if not inwin(old, u, c0, c1) and fcold: return ('old_outside', n, seed, s, u, v)
                if inwin(old, u, c0, c1) and c1 < di[v][0] and fcnew: return ('late', n, seed, s, u, v)
    return cnt
tot = 0; bad = 0
for n in range(3, 9):
    for seed in range(600):
        r = trial(n, seed, 3*n)
        if isinstance(r, tuple):
            bad += 1
            if bad <= 6: print(r)
        else: tot += r
print('insertions checked', tot, 'bad trials', bad)
