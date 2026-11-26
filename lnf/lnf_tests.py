"""Unit tests pinning the offline algorithms to their reference papers'
worked examples. Split from root lnf.py; run this file directly to execute all.
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
import graph
import dfs
import dominators
import cfg
from lnf_common import *
from lnf_offline import *

def test_tarjan_loops():
  #https://core.ac.uk/download/pdf/82032035.pdf
  #Testing Flow Graph Reducibility (1974)
  #R. Endre Tarjan
  gsucc = {1: [3, 2], 2: [6, 4, 8], 3: [7, 5], 4: [8], 5: [9, 11], 6: [10], 7: [11], 8: [10], 9: [11], 10: [2, 12], 11: [1, 12], 12: [1]}
  g = cfg.Digraph([1], [[3, 2], [6, 4, 8], [7, 5], [8], [9, 11], [10], [11], [10], [11], [2, 12], [1, 12], [1]])
  assert g.tarjan_is_reducible()
  correctdfsparents = {1: 0, 2: 1, 3: 1, 4: 2, 5: 3, 6: 2, 7: 3, 8: 4, 9: 5, 10: 6, 11: 7, 12: 11}
  correctdfspreorder = {1: 0, 3: 1, 7: 2, 11: 3, 12: 4, 5: 5, 9: 6, 2: 7, 6: 8, 10: 9, 4: 10, 8: 11}
  dfstest = dfs.dfs_interval(gsucc, 1)
  assert dfstest[0] == correctdfspreorder
  assert dfstest[2] == correctdfsparents
  #HIGHPT is the loopheaders with DFS pre order numbers instead of vertices
  correcthighpts = {0: 0, 1: 0, 2: 1, 3: 1, 4: 8, 5: 1, 6: 8, 7: 1, 8: 8, 9: 1, 10: 8, 11: 1, 12: 1}
  lnftypes = {0: 0, 1: 1, 2: 1, 3: 0, 4: 0, 5: 0, 6: 0, 7: 0, 8: 0, 9: 0, 10: 0, 11: 0, 12: 0}
  tl = g.tarjan_loops()
  assert {x: 0 if y == 0 else dfstest[0][y]+1 for x, y in tl[0].items()} == correcthighpts
  assert tl[1] == lnftypes
  #SNUMBER is just a DFS ordering of the DFS tree effectively plus one
  correctsnumber = {x: y-1 for x, y in {1: 1, 2: 2, 3: 7, 4: 3, 5: 8, 6: 5, 7: 10, 8: 4, 9: 9, 10: 6, 11: 11, 12: 12}.items()}
  gsucc = {1: [2, 3], 2: [4, 6], 3: [5, 7], 4: [8], 5: [9], 6: [10], 7: [11], 8: [], 9: [], 10: [], 11: [12], 12: []}
  assert dfs.dfs_interval(gsucc, 1)[0] == correctsnumber
  
def test_sreedhar_gao_lee_loops():
  #http://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.42.3972&rep=rep1&type=pdf
  #Identifying loops using DJ graphs (1995)
  #by Vugranam C. Sreedhar , Guang R. Gao , Yong-fong Lee , Yong-fong Leey
  g = cfg.Digraph([1], [[2, 6], [3], [4], [2, 5], [3, 6], []]) #reducible flow graph, paper has mistake in d->END edge direction
  lnf = ({1: 0, 2: 0, 3: 2, 4: 3, 5: 3, 6: 0}, {1: 0, 2: 1, 3: 1, 4: 0, 5: 0, 6: 0}, {})
  assert g.sreedhar_gao_lee_loops(1) == lnf
  g = cfg.Digraph([1], [[2, 3], [3], [2]]) #irreducible core
  lnf = ({1: 0, 2: 0, 3: 0}, {1: 0, 2: 2, 3: 2}, {2: {3}})
  assert g.sreedhar_gao_lee_loops(1) == lnf
  g = cfg.Digraph([1], [[2, 3], [3, 4], [2], [5, 6], [6], [3, 5]]) #irreducible graph with 2 irreducible loops
  correctdom = graph.Tree(1, pred_init=[0, 1, 1, 2, 4, 4])
  correctjsucc = {1: set(), 2: {3}, 3: {2}, 4: set(), 5: {6}, 6: {3, 5}}
  assert g.tarjan_dominators(1) == correctdom and g.doms[1][1] == correctjsucc
  lnf = ({1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 0}, {1: 0, 2: 2, 3: 2, 4: 2, 5: 2, 6: 2}, {5: {6}, 2: {3, 4, 5}})
  assert g.sreedhar_gao_lee_loops(1) == lnf
  #graph = {1: [2, 10], 2: [3, 4], 3: [5], 4: [5, 6], 5: [7, 8], 6: [7], 7: [9], 8: [5, 9], 9: [2, 4, 10], 10: []}
  g = cfg.Digraph([1], [[2, 10], [3, 4], [5], [5, 6], [7, 8], [7], [9], [5, 9], [2, 4, 10], []])
  correctdom = graph.Tree(1, pred_init=[0, 1, 2, 2, 2, 4, 2, 5, 2, 1])
  correctjsucc = {1: set(), 2: set(), 3: {5}, 4: {5}, 5: {7}, 6: {7}, 7: {9}, 8: {5, 9}, 9: {2, 4, 10}, 10: set()}
  assert g.tarjan_dominators(1) == correctdom and g.doms[1][1] == correctjsucc
  correct_loop = {1: 0, 2: 0, 3: 2, 4: 0, 5: 2, 6: 0, 7: 0, 8: 5, 9: 0, 10: 0}
  correct_type = {1: 0, 2: 1, 3: 0, 4: 2, 5: 2, 6: 2, 7: 2, 8: 0, 9: 2, 10: 0}
  correct_head = {5: {4, 9, 7, 6}}
  assert g.sreedhar_gao_lee_loops(1) == (correct_loop, correct_type, correct_head)
  #assert g.modified_sreedhar_gao_lee_loops() == (correct_loop, correct_type, correct_head)
  #g.steensgaard_loops()
def test_havlak_loops():
  #https://www.researchgate.net/publication/220404846_Nesting_of_Reducible_and_Irreducible_Loops
  #Nesting of Reducible and Irreducible Loops
  #Paul Havlak
  #ACM Transactions on Programming Languages and Systems, Vol. 19, No. 4, July 1997, Pages 557-567.
  gsucc = {1: [2, 9], 2: [3, 5], 3: [4], 4: [5, 6], 5: [4, 7], 6: [3, 6, 8], 7: [5], 8: [2, 9], 9: []}
  g = cfg.Digraph([1], [[2, 9], [3, 5], [4], [5, 6], [4, 7], [3, 6, 8], [5], [2, 9], []])
  dom = g.tarjan_dominators(1)
  correctdom = graph.Tree(1, pred_init=[0, 1, 2, 2, 2, 4, 5, 6, 1])
  correctdfsparents = {1: 0, 2: 1, 3: 2, 4: 3, 5: 4, 6: 4, 7: 5, 8: 6, 9: 8}
  assert g.tarjan_dominators(1) == correctdom and dfs.dfs_interval(gsucc, 1)[2] == correctdfsparents
  correct_header = {0: 0, 1: 0, 2: 0, 3: 2, 4: 3, 5: 4, 6: 3, 7: 5, 8: 2, 9: 0}
  correct_type = {0: NONHEADER, 1: NONHEADER, 2: REDUCIBLE, 3: IRREDUCIBLE, 4: IRREDUCIBLE, 5: REDUCIBLE, 6: SELF, 7: NONHEADER, 8: NONHEADER, 9: NONHEADER}
  #g = cfg.Digraph([1], list(gsucc.values()))
  header, type = g.havlak_loops()
  assert header == correct_header and type == correct_type
  gpred = graph.succ_to_pred(gsucc)
  added_nodes, added_edges, deleted_edges = havlak_fix_loops(gpred, g.dfs_tree, g.dfs_int, g.dfs_revint)
  correctmod = ({10}, {(4, 10), (10, 5), (2, 10)}, {(4, 5), (2, 5)})
  assert (added_nodes, added_edges, deleted_edges) == correctmod
  for x in added_nodes: g.add_node(x)
  for x, y in added_edges: g.add_edge(x, y)
  for x, y in deleted_edges: g.remove_edge(x, y)
  #paper has an error where delta' -> gamma is shown not delta -> gamma
  gsplit = {1: [2, 9], 2: [3, 10], 3: [4], 4: [10, 6], 10: [5], 5: [4, 7], 6: [3, 6, 8], 7: [5], 8: [2, 9], 9: []}
  assert {x: set(y) for x, y in gsplit.items()} == g.succ
  header, type = g.havlak_loops()
  correct_header = {0: 0, 1: 0, 2: 0, 3: 2, 4: 3, 5: 4, 6: 3, 7: 5, 8: 2, 9: 0, 10: 4}
  correct_type = {0: NONHEADER, 1: NONHEADER, 2: REDUCIBLE, 3: IRREDUCIBLE, 4: IRREDUCIBLE, 5: REDUCIBLE, 6: SELF, 7: NONHEADER, 8: NONHEADER, 9: NONHEADER, 10: NONHEADER}
  assert header == correct_header and type == correct_type
  
  gsucc = {1: [2, 9], 2: [5, 3], 3: [4], 4: [5, 6], 5: [4, 7], 6: [3, 6, 8], 7: [5], 8: [2, 9], 9: []} #same graph with different DFST
  correctdfsparents = {1: 0, 2: 1, 3: 6, 4: 5, 5: 2, 6: 4, 7: 5, 8: 6, 9: 8}
  assert dfs.dfs_interval(gsucc, 1)[2] == correctdfsparents
  g = cfg.Digraph([1], list(gsucc.values()))
  header, type = g.havlak_loops()
  correct_header = {0: 0, 1: 0, 2: 0, 3: 4, 4: 5, 5: 2, 6: 4, 7: 5, 8: 2, 9: 0}
  correct_type = {0: NONHEADER, 1: NONHEADER, 2: REDUCIBLE, 3: NONHEADER, 4: IRREDUCIBLE, 5: IRREDUCIBLE, 6: SELF, 7: NONHEADER, 8: NONHEADER, 9: NONHEADER}
  assert header == correct_header and type == correct_type
  #note that the newly inserted nodes must be effectively added first as tree edges in DFS as in node 2
  gsplit = {1: [2, 9], 2: [10, 3], 3: [4], 4: [10, 6], 5: [4, 7], 6: [3, 6, 8], 7: [5], 8: [2, 9], 9: [], 10: [5]}
  g = cfg.Digraph([1], list(gsplit.values()))
  header, type = g.havlak_loops()
  correct_header = {0: 0, 1: 0, 2: 0, 3: 4, 4: 10, 5: 10, 6: 4, 7: 5, 8: 2, 9: 0, 10: 2}
  correct_type = {0: NONHEADER, 1: NONHEADER, 2: REDUCIBLE, 3: NONHEADER, 4: IRREDUCIBLE, 5: REDUCIBLE, 6: SELF, 7: NONHEADER, 8: NONHEADER, 9: NONHEADER, 10: IRREDUCIBLE}
  assert header == correct_header and type == correct_type

def test_linear_havlak_mod_sgl():
  #http://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.57.5381&rep=rep1&type=pdf
  #Identifying Loops In Almost Linear Time
  #G. RAMALINGAM
  def generate_quadratic_counter_example(k):
    gsucc = {1: [2]}
    for i in range(2, k+2):
      gsucc[i] = [i+1, 2*k+3 - i] if 2*k+3 != i else [i+1]
    for i in range(k+2, 2*k+2):
      gsucc[i] = [i+1]
    for i in range(2*k+2, 3*k+2):
      gsucc[i] = [i+1, 2*(2*k+2) - i - 1]
    gsucc[3*k+2] = []
    return gsucc
  gsucc = generate_quadratic_counter_example(3)
  g = cfg.Digraph([1], list(gsucc.values()))
  assert g.dfs_tree.pred == {0: None, 1: 0, 2: 1, 3: 2, 4: 3, 5: 4, 6: 5, 7: 6, 8: 7, 9: 8, 10: 9, 11: 10}
  lnf = ({0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 5, 7: 6, 8: 7, 9: 6, 10: 5, 11: 0}, {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 2, 6: 2, 7: 1, 8: 0, 9: 0, 10: 0, 11: 0})
  assert g.havlak_loops() == lnf
  assert g.linear_havlak_loops() == lnf
  def generate_sgl_quadratic_counter_example(k):
    gsucc = {1: [2, 3, 4, 5], 2: [8], 3: [6], 4: [5, 7], 5: [9], 6: [4], 7: [3]}
    for i in range(8, 8+k*2-5):
      gsucc[i] = [i+2]
      gsucc[i+1] = [i+3]
    gsucc[8+k*2-4] = [3]
    gsucc[8+k*2-3] = []
    return gsucc
  gsucc = generate_sgl_quadratic_counter_example(3)
  g = cfg.Digraph([1], list(gsucc.values()))
  lnf = ({1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 0, 7: 0, 8: 0, 9: 0, 10: 0, 11: 0}, {1: 0, 2: 0, 3: 2, 4: 2, 5: 0, 6: 2, 7: 2, 8: 0, 9: 0, 10: 0, 11: 0}, {3: {4, 6, 7}})
  assert g.sreedhar_gao_lee_loops(1) == lnf
  assert g.modified_sreedhar_gao_lee_loops(1) == lnf
  #modified_sreedhar_gao_lee_steensgaard_loops(1)
  pass
def test_ramalingam_reduced_havlak():
  #http://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.35.8991&rep=rep1&type=pdf
  #On Loops, Dominators, and Dominance Frontiers
  #G. Ramalingam
  gsucc = {1: [2, 3], 2: [4], 3: [5], 4: [2, 5, 6], 5: [3, 4, 6], 6: []}
  g = cfg.Digraph([1], [[2, 3], [4], [5], [2, 5, 6], [3, 4, 6], []])
  gpred = graph.succ_to_pred(gsucc)
  dom = dominators.tarjan_doms(1, gsucc)
  jg = dominators.get_j_edges(gsucc, dom)
  dfs_tree, dfs_int, dfs_revint = dfs.do_dfs([1], gsucc)
  sgllnf = ({1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 0}, {1: 0, 2: 2, 3: 2, 4: 2, 5: 2, 6: 0}, {2: {3, 4, 5}})
  assert sreedhar_gao_lee_loops(gpred, dfs_tree, dfs_int, dom) == sgllnf
  steensgaardlnf = ({1: 0, 2: 0, 3: 2, 4: 2, 5: 4, 6: 0}, {1: 0, 2: 2, 3: 0, 4: 2, 5: 0, 6: 0}, {2: {3: {1}, 2: {1}}, 4: {4: {2}, 5: {3}}})
  assert steensgaard_loops(1, gpred, dfs_int) == steensgaardlnf
  havlaklnf = g.havlak_loops()
  linhavlaklnf = g.linear_havlak_loops()
  correctredhavlak = ({0: 0, 1: 0, 2: 0, 3: 2, 4: 2, 5: 2, 6: 0}, {0: 0, 1: 0, 2: 2, 3: 0, 4: 2, 5: 2, 6: 0}, {2: {4, 5}})
  redhavlaklnf = g.reduced_havlak_loops()
  assert correctredhavlak == redhavlaklnf
  newalgolnf = g.new_algo_loops()
  lnf = ({0: 0, 1: 0, 2: 0, 4: 2, 5: 4, 3: 5, 6: 0}, {0: 0, 1: 0, 2: 2, 4: 2, 5: 2, 3: 0, 6: 0}, {5: {3: {1}}, 4: {3: {1}}, 2: {3: {1}}})
  assert lnf == newalgolnf
  assert havlaklnf == linhavlaklnf
  assert lnf[:2] == havlaklnf
  #print(graph.make_graphviz_dot_text(gsucc, ';'.join((dfs.graphviz_dot_jungle(gsucc, dfs_tree, dfs_int), dominators.graphviz_dot_dj(gsucc, dominators.tarjan_doms(1, gsucc)), graphviz_dot_lnf(*newalgolnf)))))
def test_new_algo_loops():
  #https://lenx.100871.net/papers/loop-SAS.pdf
  #A New Algorithm for Identifying Loops in Decompilation
  #Tao Wei, Jian Mao, Wei Zou, Yu Chen
  gsucc = {1: [2, 3], 2: [3], 3: [2]} #irreducible core
  lnf = ({0: 0, 1: 0, 2: 0, 3: 2}, {0: 0, 1: 0, 2: 2, 3: 0}, {2: {3: {1}}})
  assert new_algo_loops(gsucc, dfs.do_dfs([1], gsucc)[1]) == lnf
  gsucc = {1: [2, 6], 2: [3], 3: [4], 4: [3, 5], 5: [2, 11], 6: [7], 7: [8], 8: [7, 9], 9: [10], 10: [6, 9, 11], 11: []} #CFG with nested loops
  lnf = ({0: 0, 1: 0, 2: 0, 3: 2, 4: 3, 5: 2, 11: 0, 6: 0, 7: 6, 8: 7, 9: 6, 10: 9}, {0: 0, 1: 0, 2: 1, 3: 1, 4: 0, 5: 0, 11: 0, 6: 1, 7: 1, 8: 0, 9: 1, 10: 0}, {})
  assert new_algo_loops(gsucc, dfs.do_dfs([1], gsucc)[1]) == lnf
  
  gsucc = {1: [2, 5], 2: [3], 3: [2, 4, 6], 4: [3, 5, 6], 5: [4], 6: []} #classic irreducible CFG
  lnf = ({0: 0, 1: 0, 2: 0, 3: 2, 4: 3, 5: 4, 6: 0}, {0: 0, 1: 0, 2: 2, 3: 2, 4: 2, 5: 0, 6: 0}, {4: {5: {1}}, 3: {5: {1}}, 2: {5: {1}}})
  assert new_algo_loops(gsucc, dfs.do_dfs([1], gsucc)[1]) == lnf
  
  gsucc = {1: [2], 2: [3], 3: [4], 4: [5], 5: [6], 6: []} #case A
  lnf = ({0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 0}, {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 0}, {})
  assert new_algo_loops(gsucc, dfs.do_dfs([1], gsucc)[1]) == lnf
  gsucc = {1: [2], 2: [3], 3: [4], 4: [5], 5: [3]} #case B
  lnf  = ({0: 0, 1: 0, 2: 0, 3: 0, 4: 3, 5: 3}, {0: 0, 1: 0, 2: 0, 3: 1, 4: 0, 5: 0}, {})
  assert new_algo_loops(gsucc, dfs.do_dfs([1], gsucc)[1]) == lnf
  gsucc = {1: [2], 2: [3], 3: [4, 5], 4: [6], 5: [6], 6: [7], 7: []} #case C
  lnf = ({0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 6: 0, 7: 0, 5: 0}, {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 6: 0, 7: 0, 5: 0}, {})
  assert new_algo_loops(gsucc, dfs.do_dfs([1], gsucc)[1]) == lnf
  gsucc = {1: [2], 2: [3], 3: [4], 4: [5, 6], 5: [7], 6: [7], 7: [8], 8: [3]} #case D
  lnf = ({0: 0, 1: 0, 2: 0, 3: 0, 4: 3, 5: 3, 7: 3, 8: 3, 6: 3}, {0: 0, 1: 0, 2: 0, 3: 1, 4: 0, 5: 0, 7: 0, 8: 0, 6: 0}, {})
  assert new_algo_loops(gsucc, dfs.do_dfs([1], gsucc)[1]) == lnf
  gsucc = {1: [2], 2: [3], 3: [4, 5], 4: [6], 5: [7], 6: [8], 7: [8], 8: [9], 9: [2, 6]} #case E
  lnf = ({0: 0, 1: 0, 2: 0, 3: 2, 4: 2, 6: 2, 8: 6, 9: 6, 5: 2, 7: 2}, {0: 0, 1: 0, 2: 1, 3: 0, 4: 0, 6: 2, 8: 0, 9: 0, 5: 0, 7: 0}, {6: {8: {7}}})
  assert new_algo_loops(gsucc, dfs.do_dfs([1], gsucc)[1]) == lnf
  gsucc = {1: [2], 2: [3], 3: [4], 4: [2, 5], 5: [3, 6], 6: [4, 5]} #tagging
  lnf = ({0: 0, 1: 0, 2: 0, 3: 2, 4: 3, 5: 4, 6: 5}, {0: 0, 1: 0, 2: 1, 3: 1, 4: 1, 5: 1, 6: 0}, {})
  assert new_algo_loops(gsucc, dfs.do_dfs([1], gsucc)[1]) == lnf
  gsucc = {1: [2], 2: [3], 3: [4, 5], 4: [6], 5: [7], 6: [8], 7: [8], 8: [6, 9], 9: [4, 10], 10: [2]} #multientry unstructuredness
  lnf = ({0: 0, 1: 0, 2: 0, 3: 2, 4: 2, 6: 4, 8: 6, 9: 4, 10: 2, 5: 2, 7: 2}, {0: 0, 1: 0, 2: 1, 3: 0, 4: 2, 6: 2, 8: 0, 9: 0, 10: 0, 5: 0, 7: 0}, {6: {8: {7}}, 4: {8: {7}}})
  assert new_algo_loops(gsucc, dfs.do_dfs([1], gsucc)[1]) == lnf
  gsucc = {1: [2], 2: [3], 3: [4], 4: [5], 5: [6], 6: [2, 7], 7: [3, 8], 8: [4, 9], 9: [5]} #overlapping unstructuredness
  lnf = ({0: 0, 1: 0, 2: 0, 3: 2, 4: 3, 5: 4, 6: 5, 7: 5, 8: 5, 9: 5}, {0: 0, 1: 0, 2: 1, 3: 1, 4: 1, 5: 1, 6: 0, 7: 0, 8: 0, 9: 0}, {})
  assert new_algo_loops(gsucc, dfs.do_dfs([1], gsucc)[1]) == lnf
def test_steensgaard_loops():
  #http://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.48.5416&rep=rep1&type=pdf
  #Sequentializing Program Dependence Graphs for Irreducible Programs (1993)
  #by Bjarne Steensgaard
  #gsucc = {1: [2], 2: [5, 7, 8], 3: [5, 7, 8], 4: [5, 7, 8], 5: [3, 4], 6: [3, 4], 7: [6, 9], 8: [6, 9], 9: []}
  gsucc = {1: [2], 2: [3, 4], 3: [5, 6], 4: [7], 5: [], 6: [4], 7: []} #sample CDG with no loops
  gpred = graph.succ_to_pred(gsucc)
  dfs_tree, dfs_int, dfs_revint = dfs.do_dfs([1], gsucc)
  lnf = ({1: 0, 2: 0, 3: 0, 6: 0, 4: 0, 5: 0, 7: 0}, {1: 0, 2: 0, 3: 0, 6: 0, 4: 0, 5: 0, 7: 0}, {}) #digraph with a loop
  assert steensgaard_loops(1, gpred, dfs_int) == lnf
  gsucc = {1: [2, 3], 2: [3], 3: [4], 4: [2]}
  gpred = graph.succ_to_pred(gsucc)
  dfs_tree, dfs_int, dfs_revint = dfs.do_dfs([1], gsucc)
  lnf = ({1: 0, 2: 0, 3: 2, 4: 2}, {1: 0, 2: 2, 3: 0, 4: 0}, {2: {3: {1}, 2: {1}}}) #digraph with nested loops
  assert steensgaard_loops(1, gpred, dfs_int) == lnf
  gsucc = {1: [2], 2: [3], 3: [4], 4: [2, 3]}
  gpred = graph.succ_to_pred(gsucc)
  dfs_tree, dfs_int, dfs_revint = dfs.do_dfs([1], gsucc)
  lnf = ({1: 0, 2: 0, 3: 2, 4: 3}, {1: 0, 2: 1, 3: 1, 4: 0}, {})
  assert steensgaard_loops(1, gpred, dfs_int) == lnf
  
  gsucc = {1: [2, 3, 4], 2: [], 3: [], 4: [5, 6], 5: [7, 8], 6: [9, 10], 7: [], 8: [6], 9: [5], 10: []} #example CDG with irreducible loop
  gpred = graph.succ_to_pred(gsucc)
  dfs_tree, dfs_int, dfs_revint = dfs.do_dfs([1], gsucc)
  lnf = ({1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 5, 8: 5, 9: 5, 7: 0, 10: 0}, {1: 0, 2: 0, 3: 0, 4: 0, 5: 2, 6: 0, 8: 0, 9: 0, 7: 0, 10: 0}, {5: {6: {4}, 5: {4}}}) 
  assert steensgaard_loops(1, gpred, dfs_int) == lnf
  
  gsucc = {1: [2, 3, 4], 2: [], 3: [], 4: [5, 6], 5: [7, 8], 6: [9, 10], 7: [], 8: [11], 9: [12], 10: [], 11: [6], 12: [5]} #example CDG modified to add closing edge nodes
  gpred = graph.succ_to_pred(gsucc)
  dfs_tree, dfs_int, dfs_revint = dfs.do_dfs([1], gsucc)
  lnf = ({1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 5, 8: 5, 11: 5, 9: 5, 12: 5, 7: 0, 10: 0}, {1: 0, 2: 0, 3: 0, 4: 0, 5: 2, 6: 0, 8: 0, 11: 0, 9: 0, 12: 0, 7: 0, 10: 0}, {5: {6: {4}, 5: {4}}})
  assert steensgaard_loops(1, gpred, dfs_int) == lnf

def test_refined_havlak_loops():
  #the refinement must reproduce the forests of the manually split graphs asserted in
  #test_havlak_loops (Havlak 1997 figures; delta/delta' erratum noted there)
  gsucc = {1: [2, 9], 2: [3, 5], 3: [4], 4: [5, 6], 5: [4, 7], 6: [3, 6, 8], 7: [5], 8: [2, 9], 9: []}
  gpred = graph.succ_to_pred(gsucc)
  header, looptype, split = refined_havlak_loops(1, gsucc, gpred, *dfs.do_dfs([1], gsucc))
  assert split == {10: 5}
  assert header == {0: 0, 1: 0, 2: 0, 3: 2, 4: 3, 5: 4, 6: 3, 7: 5, 8: 2, 9: 0, 10: 4}
  assert looptype == {0: NONHEADER, 1: NONHEADER, 2: REDUCIBLE, 3: IRREDUCIBLE, 4: IRREDUCIBLE, 5: REDUCIBLE, 6: SELF, 7: NONHEADER, 8: NONHEADER, 9: NONHEADER, 10: NONHEADER}
  gsucc = {1: [2, 9], 2: [5, 3], 3: [4], 4: [5, 6], 5: [4, 7], 6: [3, 6, 8], 7: [5], 8: [2, 9], 9: []} #same graph, different DFST
  #under this DFS the split condition does not trigger (node 5 has two back-edge preds
  #and only one other entry), so the refinement equals plain Havlak: the refinement
  #TRIGGER is DFS-dependent; the paper's second figure applies the first DFS's split
  #to the second DFS, which test_havlak_loops reproduces manually as gsplit
  gpred = graph.succ_to_pred(gsucc)
  header, looptype, split = refined_havlak_loops(1, gsucc, gpred, *dfs.do_dfs([1], gsucc))
  assert split == {}
  assert header == {0: 0, 1: 0, 2: 0, 3: 4, 4: 5, 5: 2, 6: 4, 7: 5, 8: 2, 9: 0}
  assert looptype == {0: NONHEADER, 1: NONHEADER, 2: REDUCIBLE, 3: NONHEADER, 4: IRREDUCIBLE, 5: IRREDUCIBLE, 6: SELF, 7: NONHEADER, 8: NONHEADER, 9: NONHEADER}

if __name__ == "__main__":
  test_tarjan_loops()
  test_sreedhar_gao_lee_loops()
  test_havlak_loops()
  test_linear_havlak_mod_sgl()
  test_ramalingam_reduced_havlak()
  test_new_algo_loops()
  test_steensgaard_loops()
  test_refined_havlak_loops()
  print("all lnf paper-example tests passed")
