"""Shared LNF state: constants, init, node add/remove, graphviz rendering.
Split from root lnf.py (SPECLNF.md M0); state semantics documented there (SPECLNF.md section 1).
"""
NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF = 0, 1, 2, 3
def init_lnf():
  root = 0; return [0, 0, 0], {root: 0}, {root: NONHEADER}, {}
def add_node_lnf(n, loopheaders, looptypes):
  loopheaders[n] = 0
  looptypes[n] = NONHEADER
def remove_node_lnf(n, loopheaders, looptypes):
  del loopheaders[n]
  del looptypes[n]

def graphviz_dot_lnf(loopheaders, looptypes, loopentries, pre="l", is_latex=False):
  looptypenames = ["-", "R", "I", "S"]
  edges = ";".join(pre + str(loopheaders[x]) + "->" + pre + str(x) + (" [style=invis]" if loopheaders[x] == 0 else "") for x in loopheaders)
  lbls = ";".join(pre + str(x) + " [label=" + "\"" + str(x) + " [" + looptypenames[looptypes[x]] + "]" + (("\\noexpand" if is_latex else "") + "\\n" + str(loopentries[x]) if x in loopentries else "") + "\"" + "]" for x in loopheaders)
  return edges + ";" + pre + "0 [style=invis,label=\"\"];" + lbls
