import sys, random
sys.path.insert(0, r'D:\Source\Repos\dyngraph')
import dfs
def trial(n, seed, steps):
    random.seed(seed)
    succ = {}
    tree, di, dr = dfs.init_dfs()
    for v in range(1, n+1):
        succ[v] = set(); dfs.add_node_dfs(tree, di, dr, v)
    bad = None
    for s in range(steps):
        x, y = random.randint(1, n), random.randint(1, n)
        if y in succ[x]: continue
        succ[x].add(y)
        try:
            dfs.do_inc_add_edge_dfs(succ, tree, di, dr, x, y)
            dfs.check_dfs([], succ, tree, di, dr)
        except Exception as e:
            return ('FAIL', n, seed, s, (x, y), type(e).__name__, str(e)[:80])
    return None
fails = 0; total = 0
for n in range(3, 10):
    for seed in range(1500):
        total += 1
        r = trial(n, seed, 3*n)
        if r:
            fails += 1
            if fails <= 5: print(r)
print('fails', fails, 'of', total)
