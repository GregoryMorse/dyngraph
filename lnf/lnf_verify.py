"""Verification harness bindings, randomized verification suites, timing
benchmarks and paper figure generators for the dynamic LNF algorithms.
Split from root lnf.py. M0 note: do_inc_is_reducible_tarjan_lnf (old
lnf.py:1560-1566) dropped -- wrong arity, never called.
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
import graph
import dfs
import dominators
from lnf_common import *
from lnf_red import *
from lnf_irred import *
from lnf_offline import *

def check_havlak(succ, dfs_int, loopcounts, loopheaders, looptypes, loopentries):
  new_loops = adapt_offline_havlak(new_algo_loops(succ, dfs_int))
  if new_loops != (loopcounts, loopheaders, looptypes, loopentries):
    #graphviz_dot()
    raise ValueError(succ, loopcounts, loopheaders, looptypes, loopentries, new_loops)
def check_loops(virtual_root, succ, pred, dfs_tree, dfs_int, dfs_revint, dom_tree, loopheaders, looptypes, loopentries):
  acyclic, acyclic_no_self_loops = is_acyclic(succ, dfs_tree, dfs_int), is_acyclic_no_self_loops(succ, dfs_tree, dfs_int)
  lin_loops = linear_havlak_loops(pred, dfs_tree, dfs_int, dfs_revint)
  hl = havlak_loops(pred, dfs_tree, dfs_int, dfs_revint)
  if hl != lin_loops:
    raise ValueError
  new_loops = new_algo_loops(succ, dfs_int)
  if lin_loops != new_loops[:2]: raise ValueError(lin_loops, new_loops)
  #new_loops = (*new_loops[0:2], {x: set(new_loops[2][x].keys()) for x in new_loops[2]})
  #if new_loops != (loopheaders, looptypes, {x: set(loopentries[x].keys()) for x in loopentries}):
  if new_loops != (loopheaders, looptypes, loopentries):
    #graphviz_dot()
    raise ValueError(succ, loopheaders, looptypes, loopentries, new_loops) #hl)
  rlh_loops = reduced_havlak_loops(pred, dfs_tree, dfs_int, dfs_revint)
  htorh = havlak_to_reduced_havlak(virtual_root, succ, dfs_int, dfs_revint, dom_tree)
  if rlh_loops != htorh:
    #graphviz_dot()
    raise ValueError(new_loops, rlh_loops, htorh)
  sglloops = sreedhar_gao_lee_loops(pred, dfs_tree, dfs_int, dom_tree)
  steensgaard = steensgaard_loops(virtual_root, pred, dfs_int)
  if do_tarjan_is_reducible(pred, dfs_tree, dfs_int, dfs_revint):
    if sglloops[0] != loopheaders or sglloops[1] != looptypes:
      #graphviz_dot()
      raise ValueError(sglloops, loopheaders, looptypes)
    if steensgaard[0] != loopheaders or steensgaard[1] != looptypes:
      #graphviz_dot()
      raise ValueError(steensgaard, loopheaders, looptypes)
  msglloops = modified_sreedhar_gao_lee_loops(pred, dfs_tree, dfs_int, dom_tree)
  if sglloops != msglloops:
    #graphviz_dot()
    raise ValueError(sglloops, msglloops)
  stosgl = steensgaard_to_sgl(succ, pred, dfs_tree, dfs_int, dom_tree, steensgaard)
  if sglloops[0] != stosgl[0] or sglloops[1] != stosgl[1]:
    #graphviz_dot()
    raise ValueError(steensgaard, stosgl, sglloops)

def paper_inc_dec_reducible_lnf(output_dir):
  import os
  """
  #totdigraphs = [graph.count_digraphs(n) for n in range(10)] #A002416
  totsdigraphs = [graph.count_simple_digraphs(n) for n in range(10)] #A053763
  totacycliccfgs = graph.graph_seqs(300, lambda x: graph.graph_enum(x, lambda y: graph.enum_connected_dags(y, True))) #A003025
  totcfgs = graph.graph_seqs(50000, lambda x: graph.graph_enum(x, lambda y: graph.enum_connected_digraphs(y, True, False)))
  totscfgs = graph.graph_seqs(300, lambda x: graph.graph_enum(x, lambda y: graph.enum_connected_digraphs(y, True, True))) #A003028
  print(totcfgs, totscfgs)
  totnonacyclicirredcfgs = graph.graph_seqs(300, lambda x: graph.graph_enum(x, lambda y: graph.enum_connected_digraphs(y, True, False, nonacyclic=True, reducible=False)))
  totnonacyclicirredscfgs = graph.graph_seqs(300, lambda x: graph.graph_enum(x, lambda y: graph.enum_connected_digraphs(y, True, True, nonacyclic=True, reducible=False)))
  totnonacyclicredcfgs = graph.graph_seqs(400, lambda x: graph.graph_enum(x, lambda y: graph.enum_connected_digraphs(y, True, False, nonacyclic=True, reducible=True)))
  totnonacyclicredscfgs = graph.graph_seqs(300, lambda x: graph.graph_enum(x, lambda y: graph.enum_connected_digraphs(y, True, True, nonacyclic=True, reducible=True)))
  cols = [totsdigraphs, totacycliccfgs, totcfgs, totscfgs, totnonacyclicirredcfgs, totnonacyclicirredscfgs, totnonacyclicredcfgs, totnonacyclicredscfgs]
  print(cols)
  """
  root, init = 1, [[2, 3, 5], [7], [4, 6], [3, 7, 9], [10], [3, 7, 9], [5, 8], [], [], [1, 10]]
  new_edge = (9, 3)
  succ, pred = {}, {}
  dfs_tree, dfs_int, dfs_revint = dfs.init_dfs()
  loopcounts, loopheaders, looptypes, loopentries = init_lnf()
  for x, s in enumerate(init):
    if not x+1 in succ:
      succ[x+1] = set(); pred[x+1] = set()
      dfs.add_node_dfs(dfs_tree, dfs_int, dfs_revint, x+1)
      add_node_lnf(x+1, loopheaders, looptypes)
    for y in s:
      if not y in pred:
        succ[y] = set(); pred[y] = set()
        dfs.add_node_dfs(dfs_tree, dfs_int, dfs_revint, y)
        add_node_lnf(y, loopheaders, looptypes)
      succ[x+1].add(y); pred[y].add(x+1)
      dfs.do_inc_add_edge_dfs(succ, dfs_tree, dfs_int, dfs_revint, x+1, y)
      do_inc_reducible_tarjan_lnf(x+1, y, pred, dfs_tree, dfs_int, loopcounts, loopheaders, looptypes)
      if y != root and len(pred[y]) == 1:
        bind_dec_dfs_reducible_lnf(root, y, root, succ, pred, ((dfs_tree, dfs_int, dfs_revint), (loopcounts, loopheaders, looptypes)), None)
  output = "Initial Graph with its Jungle, Dominators and LNF:\n"
  output += graph.make_graphviz_dot_text(succ, ';'.join((dfs.graphviz_dot_jungle(succ, dfs_tree, dfs_int), dominators.graphviz_dot_dj(succ, dominators.tarjan_doms(root, succ)), graphviz_dot_lnf(loopheaders, looptypes, loopentries)))) + "\n"
  succ[new_edge[0]].add(new_edge[1]); pred[new_edge[1]].add(new_edge[0])
  dfs.do_inc_add_edge_dfs(succ, dfs_tree, dfs_int, dfs_revint, new_edge[0], new_edge[1])
  do_inc_reducible_tarjan_lnf(new_edge[0], new_edge[1], pred, dfs_tree, dfs_int, loopcounts, loopheaders, looptypes)
  output += "\nGraph, Jungle, Dominators and LNF On Edge Addition (%d, %d):\n" % new_edge
  output += graph.make_graphviz_dot_text(succ, ';'.join((dfs.graphviz_dot_jungle(succ, dfs_tree, dfs_int), dominators.graphviz_dot_dj(succ, dominators.tarjan_doms(root, succ)), graphviz_dot_lnf(loopheaders, looptypes, loopentries)))) + "\n"
  new_edge = (2, 6)
  succ[new_edge[0]].add(new_edge[1]); pred[new_edge[1]].add(new_edge[0])
  dfs.do_inc_add_edge_dfs(succ, dfs_tree, dfs_int, dfs_revint, new_edge[0], new_edge[1])
  inc_havlak_lnf(new_edge[0], new_edge[1], succ, pred, dfs_tree, dfs_int, loopcounts, loopheaders, looptypes, loopentries)
  output += "\nGraph, Jungle, Dominators and LNF On Edge Addition (%d, %d):\n" % new_edge
  output += graph.make_graphviz_dot_text(succ, ';'.join((dfs.graphviz_dot_jungle(succ, dfs_tree, dfs_int), dominators.graphviz_dot_dj(succ, dominators.tarjan_doms(root, succ)), graphviz_dot_lnf(loopheaders, looptypes, loopentries)))) + "\n"
  #output += "\nGraph, Jungle, Dominators and LNF On Edge Deletion (%d, %d):\n" % new_edge
  #succ[new_edge[0]].remove(new_edge[1]); pred[new_edge[1]].remove(new_edge[0])
  #bind_dec_dfs_reducible_lnf(new_edge[0], new_edge[1], root, succ, pred, ((dfs_tree, dfs_int, dfs_revint), (loopcounts, loopheaders, looptypes)), None)
  #output += graph.make_graphviz_dot_text(succ, ';'.join((dfs.graphviz_dot_jungle(succ, dfs_tree, dfs_int), dominators.graphviz_dot_dj(succ, dominators.tarjan_doms(root, succ)), graphviz_dot_lnf(loopheaders, looptypes, loopentries)))) + "\n"
  with open(os.path.join(output_dir, 'reducible_lnf_graph_dot.txt'), "w") as f:
    f.write(output)
def paper_inc_dec_irreducible_lnf(output_dir): pass

def init_dfs_with_root(root):
  d = dfs.init_dfs()
  dfs.add_node_dfs(*d, root)
  return d  
def timing_inc_dec_reducible_lnf(output_dir):
  import os
  iterations, repeat = 10, 1
  output = ""
  results = {}
  for c in range(10, 70, 10):
    results[c] = graph.timing_test(iterations, lambda: graph.random_digraph(c), repeat, [lambda root: (*init_dfs_with_root(root), [None]), lambda root: init_with_root_lnf(root, init_lnf())],
    [lambda n, data: dfs.add_node_dfs(data[0], data[1], data[2], n), lambda n, data: add_node_lnf(n, data[1], data[2])],
    [lambda n, data: dfs.remove_node_dfs(data[0], data[1], data[2], n), lambda n, data: remove_node_lnf(n, data[1], data[2])],
    [lambda x, y, root, succ, pred, data, _: dfs.do_inc_add_edge_dfs(succ, data[0], data[1], data[2], x, y),
     lambda x, y, root, succ, pred, data, graph_data: do_inc_reducible_tarjan_lnf(x, y, pred, graph_data[0][0], graph_data[0][1], data[0], data[1], data[2])],
    [lambda x, y, root, succ, pred, data, _: bind_dfs_curedge(succ, pred, data[0], data[1], data[2], data[3], x, y),
     lambda x, y, root, succ, pred, data, graph_data: do_dec_reducible_tarjan_lnf(x, y, graph_data[0][3][0] == dfs.FORWARD_EDGE, pred, graph_data[0][0], graph_data[0][1], data[0], data[1], data[2])],
    [lambda x, y, root, succ, pred, graph_data: dfs.do_dfs([root], succ, graph_data[0][1]),
     lambda x, y, root, succ, pred, graph_data: do_tarjan_loops(pred, graph_data[0][0], graph_data[0][1], graph_data[0][2])],
    edge_condition=[lambda x, y, root, succ, pred, graph_data: check_is_reducible(x, y, root, succ, pred, graph_data[0])],
    inc_edge_condition=[lambda x, y, root, succ, pred, data, graph_data: inc_is_reducible(x, y, succ, pred, graph_data[0][0], graph_data[0][1], graph_data[0][2], graph_data[1][0], graph_data[1][1], graph_data[1][2], graph_data[1][3])],
    dec_edge_condition=[lambda x, y, root, succ, pred, data, graph_data: dec_is_reducible(x, y, succ, pred, graph_data[0][0], graph_data[0][1], graph_data[0][2], graph_data[1][0], graph_data[1][1], graph_data[1][2], graph_data[1][3])])
    print(results[c])
  for x in sorted(results):
    output += ("%d %s %s %s %s %s %s %s %s\n" % (x, *(repr(z / (iterations * repeat)) for y in results[x] for z in y)))
  with open(os.path.join(output_dir, 'lnf_reducible_paper.txt'), "w") as f:
    f.write(output)
  import matplotlib.pyplot as plt
  from matplotlib.ticker import MaxNLocator
  fig = plt.figure()
  ax1 = fig.add_subplot(111)
  ax1.plot(results.keys(), [results[x][0][0] for x in results], label="Incremental DFS")
  ax1.plot(results.keys(), [results[x][0][1] for x in results], label="Incremental LNF")
  ax1.plot(results.keys(), [results[x][1][0] for x in results], label="Decremental DFS")
  ax1.plot(results.keys(), [results[x][1][1] for x in results], label="Decremental LNF")
  ax1.plot(results.keys(), [results[x][2][0] for x in results], label="Offline DFS")
  ax1.plot(results.keys(), [results[x][2][1] for x in results], label="Offline LNF")
  #ax1.plot(results.keys(), [results[x][0][0] for x in results], label="Offline DFS")
  #ax1.plot(results.keys(), [results[x][0][1] for x in results], label="Offline LNF")
  ax1.set_xlabel("Size")  
  #ax1.set_yscale('log', base=10)
  ax1.set_ylabel("Time (s)")
  ax1.legend()
  ax1.xaxis.set_major_locator(MaxNLocator(integer=True))
  ax1.set_title("Cumulative times for DFS and LNF (n nodes, $\\frac{n^2}{2}$ edges)")
  fig.savefig(os.path.join(output_dir, "lnf_reducible.svg"), format="svg")

def bind_dfs_curedge(succ, pred, dfs_tree, dfs_int, dfs_revint, curedge, x, y):
  curedge[0] = dfs.do_classify_edge(dfs_tree, dfs_int, x, y)
  dfs.do_dec_remove_edge_dfs(succ, pred, dfs_tree, dfs_int, dfs_revint, x, y)
def timing_inc_dec_irreducible_lnf(output_dir):
  import os
  iterations, repeat = 10, 1
  output = ""
  results = {}
  for c in range(10, 50, 10):
    results[c] = graph.timing_test(iterations, lambda: graph.random_digraph(c), repeat, [lambda root: (*init_dfs_with_root(root), [None]), lambda root: init_with_root_lnf(root, init_lnf())],
    [lambda n, data: dfs.add_node_dfs(data[0], data[1], data[2], n), lambda n, data: add_node_lnf(n, data[1], data[2])],
    [lambda n, data: dfs.remove_node_dfs(data[0], data[1], data[2], n), lambda n, data: remove_node_lnf(n, data[1], data[2])],
    [lambda x, y, root, succ, pred, data, _: dfs.do_inc_add_edge_dfs(succ, data[0], data[1], data[2], x, y),
     lambda x, y, root, succ, pred, data, graph_data: inc_havlak_lnf(x, y, succ, pred, graph_data[0][0], graph_data[0][1], data[0], data[1], data[2], data[3])],
    [lambda x, y, root, succ, pred, data, _: bind_dfs_curedge(succ, pred, data[0], data[1], data[2], data[3], x, y),
     lambda x, y, root, succ, pred, data, graph_data: dec_havlak_lnf(x, y, graph_data[0][3][0] == dfs.FORWARD_EDGE, succ, pred, graph_data[0][0], graph_data[0][1], data[0], data[1], data[2], data[3], cur_edge=graph_data[0][3][0])],
    [lambda x, y, root, succ, pred, graph_data: dfs.do_dfs([root], succ, graph_data[0][1]),
     lambda x, y, root, succ, pred, graph_data: new_algo_loops(succ, graph_data[0][1])])
    print(results[c])
  for x in sorted(results):
    output += ("%d %s %s %s %s %s %s %s %s\n" % (x, *(repr(z / (iterations * repeat)) for y in results[x] for z in y)))
  with open(os.path.join(output_dir, 'lnf_paper.txt'), "w") as f:
    f.write(output)
    
def adapt_offline_havlak(data):
  from collections import Counter
  lc = Counter(data[1].values())
  return [lc[SELF], lc[REDUCIBLE], lc[IRREDUCIBLE]], data[0], data[1], data[2]
def adapt_offline_tarjan(data):
  from collections import Counter
  lc = Counter(data[1].values())
  return [lc[SELF], lc[REDUCIBLE], lc[IRREDUCIBLE]], data[0], data[1]
def bind_dec_dfs_lnf(x, y, root, succ, pred, data, _):
  cur_edge = dfs.do_classify_edge(data[0][0], data[0][1], x, y)
  moved = data[0][0].subTree(y) if cur_edge == dfs.TREE_EDGE else None
  dfs.do_dec_remove_edge_dfs(succ, pred, data[0][0], data[0][1], data[0][2], x, y)
  dec_havlak_lnf(x, y, cur_edge == dfs.FORWARD_EDGE, succ, pred, data[0][0], data[0][1], data[1][0], data[1][1], data[1][2], data[1][3], cur_edge=cur_edge, moved=moved)
def snapshot_dfs(dfs_tree, dfs_int, dfs_revint):
  #cheap structural copy of the DFS jungle, for atomic rejection of probed edge ops
  return ({x: list(y) for x, y in dfs_tree.succ.items()}, dict(dfs_tree.pred),
          list(dfs_tree.root_succ), dict(dfs_tree.level) if dfs_tree.use_depth else None,
          {x: list(y) for x, y in dfs_int.items()}, dict(dfs_revint))
def restore_dfs(snap, dfs_tree, dfs_int, dfs_revint):
  #in-place restore (callers hold references to these structures)
  tsucc, tpred, root_succ, level, ints, revints = snap
  dfs_tree.succ.clear(); dfs_tree.succ.update({x: list(y) for x, y in tsucc.items()})
  dfs_tree.pred.clear(); dfs_tree.pred.update(tpred)
  dfs_tree.root_succ[:] = root_succ
  if level is not None: dfs_tree.level.clear(); dfs_tree.level.update(level)
  dfs_int.clear(); dfs_int.update({x: list(y) for x, y in ints.items()})
  dfs_revint.clear(); dfs_revint.update(revints)
def bind_dec_dfs_reducible_lnf(x, y, root, succ, pred, data, _):
  cur_edge = dfs.do_classify_edge(data[0][0], data[0][1], x, y)
  moved = data[0][0].subTree(y) if cur_edge == dfs.TREE_EDGE else None
  #only a tree-edge deletion restructures the jungle and can therefore induce
  #irreducibility; snapshot so a rejection restores the exact pre-deletion jungle
  #(the LNF is untouched by a rejecting call -- it raises before its commit)
  snap = snapshot_dfs(data[0][0], data[0][1], data[0][2]) if moved is not None else None
  dfs.do_dec_remove_edge_dfs(succ, pred, data[0][0], data[0][1], data[0][2], x, y)
  try:
    do_dec_reducible_tarjan_lnf(x, y, cur_edge == dfs.FORWARD_EDGE, pred, data[0][0], data[0][1], data[1][0], data[1][1], data[1][2], moved=moved)
  except ValueError:
    if snap is not None: restore_dfs(snap, data[0][0], data[0][1], data[0][2])
    raise
def print_lnf(x, y, root, succ, dfs_tree, dfs_int, loopheaders, looptypes, loopentries, base, output_dir):
  graph.do_graphviz_dot(graph.make_graphviz_dot_text(succ, ';'.join((dfs.graphviz_dot_jungle(succ, dfs_tree, dfs_int), dominators.graphviz_dot_dj(succ, dominators.tarjan_doms(root, succ)), *([graphviz_dot_lnf(base[1][1], base[1][2], base[1][3], pre="bl")] if not base is None else []), graphviz_dot_lnf(loopheaders, looptypes, loopentries)))), output_dir)
def init_with_root_lnf(root, l):
  add_node_lnf(root, *l[1:3])
  return l
def verify_dyn_irreducible_lnf(output_dir, connected=False):
  iterations, nodes = 1000, 10
  graph.verification_algo_test(iterations, lambda: graph.random_digraph(nodes, connected), [lambda root: (init_dfs_with_root(root), init_with_root_lnf(root, init_lnf()))],
    [lambda n, data: (dfs.add_node_dfs(data[0][0], data[0][1], data[0][2], n), add_node_lnf(n, data[1][1], data[1][2]))],
    [lambda n, data: (dfs.remove_node_dfs(data[0][0], data[0][1], data[0][2], n), remove_node_lnf(n, data[1][1], data[1][2]))],
    [lambda x, y, root, succ, pred, data, _: (dfs.do_inc_add_edge_dfs(succ, data[0][0], data[0][1], data[0][2], x, y), inc_havlak_lnf(x, y, succ, pred, data[0][0], data[0][1], data[1][0], data[1][1], data[1][2], data[1][3]))],
    [bind_dec_dfs_lnf],
    [lambda x, y, root, succ, pred, graph_data: (dfs.do_dfs([root], succ, graph_data[0][0][1]), adapt_offline_havlak(new_algo_loops(succ, graph_data[0][0][1])))],
    print_func=lambda x, y, root, succ, pred, graph_data, base: print_lnf(x, y, root, succ, graph_data[0][0][0], graph_data[0][0][1], graph_data[0][1][1], graph_data[0][1][2], graph_data[0][1][3], base, output_dir))
def inc_is_reducible(x, y, succ, pred, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders, looptypes, loopentries):
  #probe an insertion: apply the DFS update, ask the LNF layer read-only whether the
  #edge preserves reducibility, and on rejection restore the EXACT pre-probe jungle
  #(the rejection is part of the algorithm: state is left bit-for-bit unchanged)
  snap = snapshot_dfs(dfs_tree, dfs_int, dfs_revint)
  dfs.do_inc_add_edge_dfs(succ, dfs_tree, dfs_int, dfs_revint, x, y)
  isreduce = do_inc_reducible_tarjan_lnf(x, y, pred, dfs_tree, dfs_int, loopcounts, loopheaders, looptypes, False)
  if not isreduce:
    restore_dfs(snap, dfs_tree, dfs_int, dfs_revint)
  return isreduce
def dec_is_reducible(x, y, succ, pred, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders, looptypes, loopentries):
  #rollback hook after a rejected insertion: inc_is_reducible already restored the
  #pre-probe jungle, which is a valid jungle of the graph without the edge -- no-op
  pass
def check_is_reducible(x, y, root, succ, pred, dfs_data):
  #offline verdict RELATIVE TO THE MAINTAINED JUNGLE: multi-source reducibility is a
  #property of the jungle, not of the graph alone, so the oracle must judge the same
  #jungle the dynamic DFS layer produces. Probe-insert the candidate edge into the
  #maintained DFS, evaluate offline Tarjan, restore. After a rollback (edge no longer
  #in succ) it validates the current maintained state directly.
  dfs_tree, dfs_int, dfs_revint = dfs_data[0], dfs_data[1], dfs_data[2]
  if not y in succ[x]:
    return do_tarjan_is_reducible(pred, dfs_tree, dfs_int, dfs_revint)
  snap = snapshot_dfs(dfs_tree, dfs_int, dfs_revint)
  dfs.do_inc_add_edge_dfs(succ, dfs_tree, dfs_int, dfs_revint, x, y)
  r = do_tarjan_is_reducible(pred, dfs_tree, dfs_int, dfs_revint)
  restore_dfs(snap, dfs_tree, dfs_int, dfs_revint)
  return r
def verify_dyn_reducible_lnf(output_dir, connected=False):
  iterations, nodes = 1000, 12
  graph.verification_algo_test(iterations, lambda: graph.random_digraph(nodes, connected), [lambda root: (init_dfs_with_root(root), init_with_root_lnf(root, init_lnf()))],
    [lambda n, data: (dfs.add_node_dfs(data[0][0], data[0][1], data[0][2], n), add_node_lnf(n, data[1][1], data[1][2]))],
    [lambda n, data: (dfs.remove_node_dfs(data[0][0], data[0][1], data[0][2], n), remove_node_lnf(n, data[1][1], data[1][2]))],
    [lambda x, y, root, succ, pred, data, _: (dfs.do_inc_add_edge_dfs(succ, data[0][0], data[0][1], data[0][2], x, y), do_inc_reducible_tarjan_lnf(x, y, pred, data[0][0], data[0][1], data[1][0], data[1][1], data[1][2]))],
    [bind_dec_dfs_reducible_lnf],
    [lambda x, y, root, succ, pred, graph_data: (dfs.do_dfs([root], succ, graph_data[0][0][1]), adapt_offline_tarjan(do_tarjan_loops(pred, graph_data[0][0][0], graph_data[0][0][1], graph_data[0][0][2])))],
    comparer=lambda x, y: x[0] == y[0] and x[1][:3] == y[1],
    edge_condition=[lambda x, y, root, succ, pred, graph_data: check_is_reducible(x, y, root, succ, pred, graph_data[0][0])],
    inc_edge_condition=[lambda x, y, root, succ, pred, data, _: inc_is_reducible(x, y, succ, pred, data[0][0], data[0][1], data[0][2], data[1][0], data[1][1], data[1][2], data[1][3])],
    dec_edge_condition=[lambda x, y, root, succ, pred, data, _: dec_is_reducible(x, y, succ, pred, data[0][0], data[0][1], data[0][2], data[1][0], data[1][1], data[1][2], data[1][3])],
    print_func=lambda x, y, root, succ, pred, graph_data, base: print_lnf(x, y, root, succ, graph_data[0][0][0], graph_data[0][0][1], graph_data[0][1][1], graph_data[0][1][2], {}, (base[0], (*base[1], {})) if not base is None else None, output_dir))
# ── SPECLNF.md M3/M4: reachable model, structural invariants, ordered/interleaved suites ──
# Model (SPECLNF.md section 3, Option R): every node with an incident edge is reachable
# from the root; nodes become isolated before they are deleted. Multi-source states are
# out of scope (SPECLNF.md F2/F3 documents the failures outside the model).

def reachable_from(succ, root):
  seen, stack = {root}, [root]
  while len(stack) != 0:
    x = stack.pop()
    for y in succ[x]:
      if not y in seen: seen.add(y); stack.append(y)
  return seen
def check_reachable_model(root, succ, pred):
  seen = reachable_from(succ, root)
  bad = [x for x in succ if not x in seen and (len(succ[x]) != 0 or len(pred[x]) != 0)]
  if len(bad) != 0: raise ValueError("reachable-model precondition violated", bad)
def check_lnf_invariants(dfs_int, loopcounts, loopheaders, looptypes, loopentries):
  #structural invariants I2a/I3/I4 of SPECLNF.md section 9 (oracle-free)
  from collections import Counter
  cnt = Counter(looptypes.values())
  if loopcounts != [cnt[SELF], cnt[REDUCIBLE], cnt[IRREDUCIBLE]]:
    raise ValueError("I4: loopcounts inconsistent with looptypes", loopcounts, cnt)
  for h in loopentries:
    if looptypes[h] != IRREDUCIBLE: raise ValueError("I4: entries on non-IRREDUCIBLE header", h, looptypes[h])
    if len(loopentries[h]) == 0: raise ValueError("I3: empty entry dict retained", h)
    for v in loopentries[h]:
      if len(loopentries[h][v]) == 0: raise ValueError("I3: empty entry pred set retained", h, v)
      if not dfs.do_isAncestor(dfs_int, h, v): raise ValueError("I3b: entry node not a descendant of header", h, v)
      for f in loopentries[h][v]:
        if dfs.do_isAncestor(dfs_int, h, f): raise ValueError("I3: internal entry pred", h, v, f)
  for h, t in looptypes.items():
    if t == IRREDUCIBLE and not h in loopentries: raise ValueError("I4: IRREDUCIBLE without entries", h)
  for x, h in loopheaders.items():
    if h != 0:
      if looptypes[h] != REDUCIBLE and looptypes[h] != IRREDUCIBLE:
        raise ValueError("I4: body node under non-loop header", x, h, looptypes[h])
      if not dfs.do_isAncestor(dfs_int, h, x):
        raise ValueError("I2a: header not a DFS ancestor of body node", x, h)
def random_reachable_adds(root, nodes, nedges, rng):
  #insertion order that introduces every new node as the target of a reachable source
  succ, adds, avail, next_node = {root: set()}, [], [root], 2
  while len(adds) < nedges:
    a = rng.choice(avail)
    if next_node <= nodes and rng.random() < 0.4:
      b = next_node; next_node += 1; succ[b] = set(); avail.append(b)
    else: b = rng.choice(avail)
    if b in succ[a]: continue
    succ[a].add(b); adds.append((a, b))
  return adds
def random_reachable_removal_order(root, adds, rng):
  #arbitrary deletion order subject to the reachable model (isolated nodes get pruned)
  succ = {}
  for a, b in adds:
    succ.setdefault(a, set()).add(b); succ.setdefault(b, set())
  edges, rems = list(adds), []
  while len(edges) != 0:
    rng.shuffle(edges)
    picked = None
    for i, (a, b) in enumerate(edges):
      succ[a].remove(b)
      pred_cnt = {}
      for x in succ:
        for y in succ[x]: pred_cnt[y] = pred_cnt.get(y, 0) + 1
      seen = reachable_from(succ, root)
      if all(x in seen or len(succ[x]) == 0 and pred_cnt.get(x, 0) == 0 for x in succ):
        picked = i; break
      succ[a].add(b)
    if picked is None: raise ValueError("no reachability-preserving removal exists", edges)
    rems.append(edges.pop(picked))
  return rems
def _lnf_seq_state(root):
  d = init_dfs_with_root(root)
  l = init_with_root_lnf(root, init_lnf())
  return {root: set()}, {root: set()}, d, l
def _lnf_seq_add(succ, pred, d, l, a, b):
  for n in (a, b):
    if not n in succ:
      succ[n] = set(); pred[n] = set()
      dfs.add_node_dfs(d[0], d[1], d[2], n)
      add_node_lnf(n, l[1], l[2])
  succ[a].add(b); pred[b].add(a)
  dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
  inc_havlak_lnf(a, b, succ, pred, d[0], d[1], l[0], l[1], l[2], l[3])
def _lnf_seq_rem(root, succ, pred, d, l, a, b):
  succ[a].remove(b); pred[b].remove(a)
  bind_dec_dfs_lnf(a, b, root, succ, pred, ((d[0], d[1], d[2]), l), None)
  for n in (a, b):
    if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
      del succ[n]; del pred[n]
      dfs.remove_node_dfs(d[0], d[1], d[2], n)
      remove_node_lnf(n, l[1], l[2])
def _lnf_seq_check(op, root, succ, pred, d, l):
  check_reachable_model(root, succ, pred)
  base = adapt_offline_havlak(new_algo_loops(succ, dfs.do_dfs([root], succ, d[1])[1]))
  cur = (list(l[0]), l[1], l[2], l[3])
  if (list(base[0]), base[1], base[2], base[3]) != cur:
    raise ValueError("dynamic LNF diverged from oracle", op, {x: sorted(y) for x, y in succ.items()}, base, cur)
  check_lnf_invariants(d[1], l[0], l[1], l[2], l[3])
def verify_dyn_irreducible_lnf_ordered(output_dir, iterations=1000, nodes=10, nedges=20, seed=0):
  #arbitrary (non-LIFO) deletion orders within the reachable model; SPECLNF.md M2/M3
  import random
  rng, root = random.Random(seed), 1
  for it in range(iterations):
    adds = random_reachable_adds(root, nodes, nedges, rng)
    rems = random_reachable_removal_order(root, adds, rng)
    succ, pred, d, l = _lnf_seq_state(root)
    for a, b in adds:
      _lnf_seq_add(succ, pred, d, l, a, b)
      _lnf_seq_check(("add", a, b, it), root, succ, pred, d, l)
    for a, b in rems:
      _lnf_seq_rem(root, succ, pred, d, l, a, b)
      _lnf_seq_check(("rem", a, b, it), root, succ, pred, d, l)
def verify_dyn_irreducible_lnf_interleaved(output_dir, seeds=100, steps=300, maxnodes=9, seed0=0):
  #interleaved insert/delete sequences within the reachable model; SPECLNF.md M2/M3
  import random
  root = 1
  for s in range(seed0, seed0 + seeds):
    rng = random.Random(s)
    succ, pred, d, l = _lnf_seq_state(root)
    next_node = 2
    for step in range(steps):
      edges = [(a, b) for a in succ for b in succ[a]]
      if len(edges) == 0 or rng.random() < 0.6:
        seen, ab = reachable_from(succ, root), None
        for _ in range(30):
          a = rng.choice(sorted(seen))
          if next_node <= maxnodes and rng.random() < 0.3: b = next_node
          else: b = rng.choice(sorted(succ))
          if not b in succ or not b in succ[a]: ab = (a, b); break
        if ab is None: continue
        a, b = ab
        if b == next_node: next_node += 1
        _lnf_seq_add(succ, pred, d, l, a, b)
        _lnf_seq_check(("add", a, b, s, step), root, succ, pred, d, l)
      else:
        rng.shuffle(edges)
        picked = None
        for a, b in edges:
          succ[a].remove(b); pred[b].remove(a)
          seen = reachable_from(succ, root)
          if all(x in seen or len(succ[x]) == 0 and len(pred[x]) == 0 for x in succ):
            picked = (a, b); break
          succ[a].add(b); pred[b].add(a)
        if picked is None: continue
        a, b = picked
        succ[a].add(b); pred[b].add(a) #undo probe; _lnf_seq_rem re-removes with DFS/LNF updates
        _lnf_seq_rem(root, succ, pred, d, l, a, b)
        _lnf_seq_check(("rem", a, b, s, step), root, succ, pred, d, l)

# ── dedicated reducible-only sequence drivers (referee-requested; paper section 8) ──
# These drive ONLY do_inc_reducible_tarjan_lnf / do_dec_reducible_tarjan_lnf: an
# insertion is first probed read-only (irreducible_is_error=False); if it would make
# the graph irreducible it is undone at the DFS layer and skipped, so every state in
# the sequence is reducible and within the reachable model.
def _red_seq_state(root):
  d = init_dfs_with_root(root)
  l = init_with_root_lnf(root, init_lnf())
  return {root: set()}, {root: set()}, d, l
def _red_seq_check(op, root, succ, pred, d, l):
  check_reachable_model(root, succ, pred)
  base = adapt_offline_tarjan(do_tarjan_loops(pred, *dfs.do_dfs([root], succ, d[1])))
  cur = (list(l[0]), l[1], l[2])
  if (list(base[0]), base[1], base[2]) != cur:
    raise ValueError("dynamic reducible LNF diverged from oracle", op, {x: sorted(y) for x, y in succ.items()}, base, cur)
  check_lnf_invariants(d[1], l[0], l[1], l[2], l[3])
REJECTION_CROSSCHECK = True #every rejection is verified NECESSARY against the
#independent offline verdict on the same repaired jungle (both directions); a
#false positive raises. Cost is paid only on rejections, never on the fast path.
def _crosscheck_rejected_add(succ, pred, d, a, b):
  #the probe rejected (a,b): replay the DFS repair on a snapshot and ask the
  #offline oracle; if the post-insertion jungle-relative graph is reducible,
  #the rejection was a false positive
  snap = snapshot_dfs(d[0], d[1], d[2])
  dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
  verdict = do_tarjan_is_reducible(pred, d[0], d[1], d[2])
  restore_dfs(snap, d[0], d[1], d[2])
  if verdict:
    raise ValueError("insertion rejection FALSE POSITIVE", a, b,
                     {x: sorted(y) for x, y in succ.items()})
def _crosscheck_rejected_rem(succ, pred, d, a, b):
  #the deletion of (a,b) was rejected: replay the DFS repair on a snapshot and
  #ask the offline oracle on the repaired jungle; reducible => false positive
  snap = snapshot_dfs(d[0], d[1], d[2])
  succ[a].remove(b); pred[b].remove(a)
  dfs.do_dec_remove_edge_dfs(succ, pred, d[0], d[1], d[2], a, b)
  verdict = do_tarjan_is_reducible(pred, d[0], d[1], d[2])
  restore_dfs(snap, d[0], d[1], d[2])
  succ[a].add(b); pred[b].add(a)
  if verdict:
    raise ValueError("deletion rejection FALSE POSITIVE", a, b,
                     {x: sorted(y) for x, y in succ.items()})
def _red_seq_add(succ, pred, d, l, a, b):
  #returns False (and leaves the graph unchanged) if the edge would break reducibility;
  #rejection restores the exact pre-probe jungle (snapshot), so it is bit-for-bit atomic
  for n in (a, b):
    if not n in succ:
      succ[n] = set(); pred[n] = set()
      dfs.add_node_dfs(d[0], d[1], d[2], n)
      add_node_lnf(n, l[1], l[2])
  succ[a].add(b); pred[b].add(a)
  snap = snapshot_dfs(d[0], d[1], d[2])
  dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
  if not do_inc_reducible_tarjan_lnf(a, b, pred, d[0], d[1], l[0], l[1], l[2], False):
    restore_dfs(snap, d[0], d[1], d[2])
    if REJECTION_CROSSCHECK: _crosscheck_rejected_add(succ, pred, d, a, b)
    succ[a].remove(b); pred[b].remove(a)
    for n in (a, b):
      if n != 1 and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
        del succ[n]; del pred[n]
        dfs.remove_node_dfs(d[0], d[1], d[2], n)
        remove_node_lnf(n, l[1], l[2])
    return False
  do_inc_reducible_tarjan_lnf(a, b, pred, d[0], d[1], l[0], l[1], l[2])
  return True
def _red_seq_rem(root, succ, pred, d, l, a, b):
  #returns False (and leaves the graph unchanged) if the deletion would leave the
  #jungle-relative graph irreducible: the symmetric rejection to _red_seq_add
  succ[a].remove(b); pred[b].remove(a)
  try:
    bind_dec_dfs_reducible_lnf(a, b, root, succ, pred, ((d[0], d[1], d[2]), l), None)
  except ValueError:
    succ[a].add(b); pred[b].add(a)
    if REJECTION_CROSSCHECK: _crosscheck_rejected_rem(succ, pred, d, a, b)
    return False
  for n in (a, b):
    if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
      del succ[n]; del pred[n]
      dfs.remove_node_dfs(d[0], d[1], d[2], n)
      remove_node_lnf(n, l[1], l[2])
  return True
def verify_dyn_reducible_lnf_ordered(output_dir, iterations=1000, nodes=10, nedges=20, seed=0):
  import random
  rng, root = random.Random(seed), 1
  ops = [0, 0, 0, 0]  #accepted adds, rejected adds, removes, rejected removes
  for it in range(iterations):
    adds = random_reachable_adds(root, nodes, nedges, rng)
    succ, pred, d, l = _red_seq_state(root)
    kept = []
    for a, b in adds:
      if _red_seq_add(succ, pred, d, l, a, b):
        kept.append((a, b)); ops[0] += 1
        _red_seq_check(("add", a, b, it), root, succ, pred, d, l)
      else: ops[1] += 1
    rems = random_reachable_removal_order(root, kept, rng)
    for a, b in rems:
      if _red_seq_rem(root, succ, pred, d, l, a, b): ops[2] += 1
      else: ops[3] += 1
      _red_seq_check(("rem", a, b, it), root, succ, pred, d, l)
  return ops
def verify_dyn_reducible_lnf_interleaved(output_dir, seeds=100, steps=300, maxnodes=9, seed0=0):
  import random
  root = 1
  ops = [0, 0, 0, 0]
  for s in range(seed0, seed0 + seeds):
    rng = random.Random(s)
    succ, pred, d, l = _red_seq_state(root)
    next_node = 2
    for step in range(steps):
      edges = [(a, b) for a in succ for b in succ[a]]
      if len(edges) == 0 or rng.random() < 0.6:
        seen, ab = reachable_from(succ, root), None
        for _ in range(30):
          a = rng.choice(sorted(seen))
          if next_node <= maxnodes and rng.random() < 0.3: b = next_node
          else: b = rng.choice(sorted(succ))
          if not b in succ or not b in succ[a]: ab = (a, b); break
        if ab is None: continue
        a, b = ab
        if b == next_node: next_node += 1
        if _red_seq_add(succ, pred, d, l, a, b):
          ops[0] += 1
          _red_seq_check(("add", a, b, s, step), root, succ, pred, d, l)
        else: ops[1] += 1
      else:
        rng.shuffle(edges)
        picked = None
        for a, b in edges:
          succ[a].remove(b); pred[b].remove(a)
          seen = reachable_from(succ, root)
          if all(x in seen or len(succ[x]) == 0 and len(pred[x]) == 0 for x in succ):
            picked = (a, b); break
          succ[a].add(b); pred[b].add(a)
        if picked is None: continue
        a, b = picked
        succ[a].add(b); pred[b].add(a) #undo probe; _red_seq_rem re-removes with updates
        if _red_seq_rem(root, succ, pred, d, l, a, b): ops[2] += 1
        else: ops[3] += 1
        _red_seq_check(("rem", a, b, s, step), root, succ, pred, d, l)
  return ops

# ── REAL LNF-driven dynamic dominator verification (was a stub in dominators.py) ──
# Maintains, side by side on interleaved reachable-model sequences: the DFS jungle,
# the Havlak LNF core, and the dominator tree + J-edge sets updated by
# dominators.inc_dom_sreedhar_gao_lee / dec_dom_sreedhar_gao_lee with METHOD_LNF,
# whose deletion path consults the core's loopentries. After every operation the
# dominator pair is compared against dominators.tarjan_doms_jedges from scratch.
def verify_dyn_dominators_lnf(output_dir, seeds=50, steps=200, maxnodes=9, seed0=0):
  import random
  root = 1
  ops = [0, 0]
  for s in range(seed0, seed0 + seeds):
    rng = random.Random(s)
    succ, pred, d, l = _lnf_seq_state(root)
    dom_tree, jsucc = dominators.init_dom(root)
    next_node = 2
    def check(op):
      base_dom, base_j = dominators.tarjan_doms_jedges(root, succ)
      if dom_tree != base_dom or jsucc != base_j:
        raise ValueError("LNF-driven dynamic dominators diverged from oracle", op, {x: sorted(y) for x, y in succ.items()}, (dom_tree.pred, jsucc), (base_dom.pred, base_j))
    for step in range(steps):
      edges = [(a, b) for a in succ for b in succ[a]]
      if len(edges) == 0 or rng.random() < 0.6:
        seen, ab = reachable_from(succ, root), None
        for _ in range(30):
          a = rng.choice(sorted(seen))
          if next_node <= maxnodes and rng.random() < 0.3: b = next_node
          else: b = rng.choice(sorted(succ))
          if not b in succ or not b in succ[a]: ab = (a, b); break
        if ab is None: continue
        a, b = ab
        if b == next_node: next_node += 1
        _lnf_seq_add(succ, pred, d, l, a, b)
        dominators.inc_dom_sreedhar_gao_lee(succ, dom_tree, jsucc, a, b)
        ops[0] += 1
        check(("add", a, b, s, step))
      else:
        rng.shuffle(edges)
        picked = None
        for a, b in edges:
          succ[a].remove(b); pred[b].remove(a)
          seen = reachable_from(succ, root)
          if all(x in seen or len(succ[x]) == 0 and len(pred[x]) == 0 for x in succ):
            picked = (a, b); break
          succ[a].add(b); pred[b].add(a)
        if picked is None: continue
        a, b = picked
        #edge already removed from succ/pred by the probe; update DFS+LNF, then
        #dominators (which must still see pred[y]), then prune isolated nodes
        bind_dec_dfs_lnf(a, b, root, succ, pred, ((d[0], d[1], d[2]), l), None)
        dominators.dec_dom_sreedhar_gao_lee(succ, pred, dom_tree, jsucc, d[0], d[1], l[3], a, b, dominators.METHOD_LNF)
        for n in (a, b):
          if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
            del succ[n]; del pred[n]
            dfs.remove_node_dfs(d[0], d[1], d[2], n)
            remove_node_lnf(n, l[1], l[2])
          if n != root and not n in succ and n in dom_tree.pred:
            dom_tree.remove_node(n); jsucc.pop(n, None)
        ops[1] += 1
        check(("rem", a, b, s, step))
  return ops
