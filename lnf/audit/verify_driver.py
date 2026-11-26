import sys, time, traceback, random
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, __import__("os").path.join(_root, "lnf"))
import graph, dfs
def run_irreducible(lnfmod, connected, nodes, iterations, seed):
  graph.verification_algo_test(iterations, lambda: graph.random_digraph(nodes, connected),
    [lambda root: (lnfmod.init_dfs_with_root(root), lnfmod.init_with_root_lnf(root, lnfmod.init_lnf()))],
    [lambda n, data: (dfs.add_node_dfs(data[0][0], data[0][1], data[0][2], n), lnfmod.add_node_lnf(n, data[1][1], data[1][2]))],
    [lambda n, data: (dfs.remove_node_dfs(data[0][0], data[0][1], data[0][2], n), lnfmod.remove_node_lnf(n, data[1][1], data[1][2]))],
    [lambda x, y, root, succ, pred, data, _: (dfs.do_inc_add_edge_dfs(succ, data[0][0], data[0][1], data[0][2], x, y), lnfmod.inc_havlak_lnf(x, y, succ, pred, data[0][0], data[0][1], data[1][0], data[1][1], data[1][2], data[1][3]))],
    [lnfmod.bind_dec_dfs_lnf],
    [lambda x, y, root, succ, pred, graph_data: (dfs.do_dfs([root], succ, graph_data[0][0][1]), lnfmod.adapt_offline_havlak(lnfmod.new_algo_loops(succ, graph_data[0][0][1])))],
    seed=seed)

def run_reducible(lnfmod, connected, nodes, iterations, seed):
  def remove_reducible(x, y, root, succ, pred, data, _):
    #deletion-side rejection semantics: a tree-edge deletion whose DFS repair leaves
    #the jungle-relative graph irreducible raises; the edge (and jungle) are restored
    #and the op counts as a rejection affirming the reducibility invariant
    try:
      lnfmod.bind_dec_dfs_reducible_lnf(x, y, root, succ, pred, data, _)
    except ValueError:
      succ[x].add(y); pred[y].add(x)
  graph.verification_algo_test(iterations, lambda: graph.random_digraph(nodes, connected),
    [lambda root: (lnfmod.init_dfs_with_root(root), lnfmod.init_with_root_lnf(root, lnfmod.init_lnf()))],
    [lambda n, data: (dfs.add_node_dfs(data[0][0], data[0][1], data[0][2], n), lnfmod.add_node_lnf(n, data[1][1], data[1][2]))],
    [lambda n, data: (dfs.remove_node_dfs(data[0][0], data[0][1], data[0][2], n), lnfmod.remove_node_lnf(n, data[1][1], data[1][2]))],
    [lambda x, y, root, succ, pred, data, _: (dfs.do_inc_add_edge_dfs(succ, data[0][0], data[0][1], data[0][2], x, y), lnfmod.do_inc_reducible_tarjan_lnf(x, y, pred, data[0][0], data[0][1], data[1][0], data[1][1], data[1][2]))],
    [remove_reducible],
    [lambda x, y, root, succ, pred, graph_data: (dfs.do_dfs([root], succ, graph_data[0][0][1]), lnfmod.adapt_offline_tarjan(lnfmod.do_tarjan_loops(pred, graph_data[0][0][0], graph_data[0][0][1], graph_data[0][0][2])))],
    comparer=lambda x, y: x[0] == y[0] and x[1][:3] == y[1],
    edge_condition=[lambda x, y, root, succ, pred, graph_data: lnfmod.check_is_reducible(x, y, root, succ, pred, graph_data[0][0])],
    inc_edge_condition=[lambda x, y, root, succ, pred, data, _: lnfmod.inc_is_reducible(x, y, succ, pred, data[0][0], data[0][1], data[0][2], data[1][0], data[1][1], data[1][2], data[1][3])],
    dec_edge_condition=[lambda x, y, root, succ, pred, data, _: lnfmod.dec_is_reducible(x, y, succ, pred, data[0][0], data[0][1], data[0][2], data[1][0], data[1][1], data[1][2], data[1][3])],
    seed=seed)

if __name__ == "__main__":
  import importlib
  modname = sys.argv[1] if len(sys.argv) > 1 else "lnf"
  kind = sys.argv[2] if len(sys.argv) > 2 else "irr"
  connected = sys.argv[3] == "1" if len(sys.argv) > 3 else True
  nodes = int(sys.argv[4]) if len(sys.argv) > 4 else 10
  iterations = int(sys.argv[5]) if len(sys.argv) > 5 else 200
  seeds = [int(s) for s in sys.argv[6].split(",")] if len(sys.argv) > 6 else [0, 1, 2, 3, 4]
  lnfmod = importlib.import_module(modname)
  fails = 0
  for seed in seeds:
    t0 = time.time()
    try:
      (run_irreducible if kind == "irr" else run_reducible)(lnfmod, connected, nodes, iterations, seed)
      print(f"PASS mod={modname} kind={kind} conn={connected} n={nodes} it={iterations} seed={seed} ({time.time()-t0:.1f}s)")
    except Exception as e:
      fails += 1
      print(f"FAIL mod={modname} kind={kind} conn={connected} n={nodes} it={iterations} seed={seed}: {type(e).__name__}: {str(e)[:600]}")
      tb = traceback.format_exc().splitlines()
      print("  " + "\n  ".join(tb[-8:]))
  sys.exit(1 if fails else 0)
