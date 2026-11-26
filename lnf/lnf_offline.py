"""Offline LNF algorithms and conversions used as correctness oracles:
Tarjan (reducible), Havlak, linear Havlak, reduced Havlak (Ramalingam),
Wei-Mao-Zou-Chen (new_algo_loops), Sreedhar-Gao-Lee, Steensgaard, plus
reducibility predicates. Split from root lnf.py.
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
import graph
import sccreach
import dfs
import dominators
from lnf_common import NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF

def steensgaard_to_sgl(succ, pred, dfs_tree, dfs_int, dom_tree, steensgaard): #SGL finds more reducible loops, while Steensgaard finds nested irreducibles
  def reachUnder(header, worklist):
    loopBody = set()
    while len(worklist) != 0:
      y = worklist.pop()
      loopBody.add(y)
      for z in pred[y] | (set.union(*(pred[z] for z in steensgaard[2][y])) if y in steensgaard[2] else set()):
        zprime = findLoopParent(z, header)
        if not dfs.do_isAncestor(dfs_int, header, zprime): pass
        elif zprime != header and not zprime in loopBody and not zprime in worklist:
          worklist.add(zprime)
    return loopBody
  def findLoopParent(z, x):
    while steensgaard[0][z] != 0 and dom_tree.level[steensgaard[0][z]] > dom_tree.level[x]:
      z = steensgaard[0][z]
    return z
  def needFlatten(x): return steensgaard[1][x] == IRREDUCIBLE and (steensgaard[0][x] == 0 or dom_tree.level[steensgaard[0][x]] < dom_tree.level[x])
  sgl = steensgaard[0].copy(), steensgaard[1].copy(), {}
  levels = dom_tree.treeByLevel()
  for i in range(len(levels) - 1, -1, -1):
    for x in levels[i]:
      checkx = steensgaard[0][x]
      while checkx != 0 and not needFlatten(checkx) and (steensgaard[0][checkx] == 0 or dom_tree.level[steensgaard[0][checkx]] >= dom_tree.level[checkx]):
        checkx = steensgaard[0][checkx]
      if steensgaard[1][x] == IRREDUCIBLE or checkx != 0 and needFlatten(checkx):
        bjEdges = set()
        for w in {findLoopParent(z, x) for z in pred[x]}:
          if w != x and dominators.isBackJEdge(dom_tree, w, x): bjEdges.add(w)
        if len(bjEdges) != 0:
          r = reachUnder(x, bjEdges)
          for z in r:
            zprime = z
            while zprime != 0:
              if steensgaard[0][zprime] in sgl[2]:
                if z in sgl[2][steensgaard[0][zprime]]: sgl[2][steensgaard[0][zprime]].remove(z); break
              zprime = steensgaard[0][zprime]
            sgl[0][z] = x
            if any(y != z and dfs.do_isBackEdge(dfs_tree, dfs_int, y, z) for y in pred[z]):
              if not z in sgl[2]: sgl[1][z] = REDUCIBLE
            else:
              sgl[1][z] = NONHEADER if not z in succ[z] else SELF
      if checkx != 0 and needFlatten(checkx):
        sgl[0][x] = 0
        sgl[1][x] = IRREDUCIBLE
        if not checkx in sgl[2]: sgl[2][checkx] = set()
        sgl[2][checkx].add(x)
  return sgl
def is_acyclic(succ, dfs_tree, dfs_int):
  return not any(dfs.do_isBackEdge(dfs_tree, dfs_int, x, y) for x in succ for y in succ[x])
def is_acyclic_no_self_loops(succ, dfs_tree, dfs_int):
  return not any(dfs.do_isBackEdge(dfs_tree, dfs_int, x, y) for x in succ for y in succ[x] if x != y)
def do_tarjan_is_reducible(pred, dfs_tree, dfs_int, dfs_revint):
  lp = graph.DisjointSet(pred.keys())
  for widx in reversed(dfs_revint):
    w = dfs_revint[widx]
    if w == 0 or dfs_int[w][1] == widx: continue
    p = set()
    worklist = {lp.find(v) for v in pred[w] if dfs.do_isBackEdge(dfs_tree, dfs_int, v, w)}
    if w in worklist: worklist.remove(w)
    while len(worklist) != 0:
      x = worklist.pop()
      p.add(x)
      for y in pred[x]:
        if y == x or dfs.do_isBackEdge(dfs_tree, dfs_int, y, x): continue
        yprime = lp.find(y)
        if not dfs.do_isAncestor(dfs_int, w, yprime):
          #assert any(x == IRREDUCIBLE for x in havlak_loops(pred, dfs_tree, dfs_int, dfs_revint)[1].values())
          return False
        if not yprime in p and yprime != w: worklist.add(yprime)
    for x in p: lp.union(w, x, True)
  return True
def do_tarjan_loops(pred, dfs_tree, dfs_int, dfs_revint):
  #do_tarjan_is_reducible(pred, dfs_tree, dfs_int, dfs_revint) == True
  loopParent, type = {x: 0 for x in pred}, {x: NONHEADER for x in pred}
  loopParent[0] = 0; type[0] = NONHEADER
  lp = graph.DisjointSet(pred.keys())
  for widx in reversed(dfs_revint):
    w = dfs_revint[widx]
    if w == 0 or dfs_int[w][1] == widx: continue
    loopBody = set()
    worklist = {lp.find(y) for y in pred[w] if dfs.do_isBackEdge(dfs_tree, dfs_int, y, w)}
    if w in worklist: worklist.remove(w); type[w] = SELF
    if len(worklist) != 0: type[w] = REDUCIBLE
    while len(worklist) != 0:
      x = worklist.pop()
      loopBody.add(x)
      for z in pred[x]:
        if z == x or dfs.do_isBackEdge(dfs_tree, dfs_int, z, x): continue
        zprime = lp.find(z)
        if not dfs.do_isAncestor(dfs_int, w, zprime): raise ValueError("Irreducible")
        if not zprime in loopBody and zprime != w and not zprime in worklist:
          worklist.add(zprime)
    for z in loopBody:
      loopParent[z] = w
      lp.union(w, z, True)
  return loopParent, type
def havlak_loops(pred, dfs_tree, dfs_int, dfs_revint):
  header, type = {x: 0 for x in pred}, {x: NONHEADER for x in pred}
  header[0] = 0; type[0] = NONHEADER
  djs = graph.DisjointSet(pred)
  nonBackPreds = {x: set(filter(lambda y: not dfs.do_isBackEdge(dfs_tree, dfs_int, y, x), pred[x])) for x in pred}
  for widx in reversed(dfs_revint):
    w = dfs_revint[widx]
    if w == 0 or dfs_int[w][1] == widx: continue
    p = set()
    for v in pred[w]:
      if not dfs.do_isBackEdge(dfs_tree, dfs_int, v, w): continue
      if v != w: p.add(djs.find(v))
      else: type[w] = SELF
    worklist = p.copy()
    if len(p) != 0: type[w] = REDUCIBLE
    while len(worklist) != 0:
      x = worklist.pop()
      for y in nonBackPreds[x]:
        yprime = djs.find(y)
        if not dfs.do_isAncestor(dfs_int, w, yprime):
          type[w] = IRREDUCIBLE
          nonBackPreds[w].add(yprime)
        elif not yprime in p and yprime != w:
          p.add(yprime); worklist.add(yprime)
    for x in p:
      header[x] = w
      djs.union(w, x, True)
  return header, type #, {x: {y for y in nonBackPreds[x] if not y in pred[x]} for x in nonBackPreds if not nonBackPreds[x].issubset(pred[x])}
def havlak_fix_loops(pred, dfs_tree, dfs_int, dfs_revint): #insert new header nodes so when reducible and irreducible loops share a header, the reducible loop will be identified
  redBackIn, otherIn = {}, {}
  added_nodes, added_edges, deleted_edges = set(), set(), set()
  wprime = max(pred) + 1 #max, not len: node ids may be sparse in dynamic states
  for widx in sorted(dfs_revint): #deterministic under maintained dfs_revint dicts
    w = dfs_revint[widx]
    if w == 0 or dfs_int[w][1] == widx: continue
    redBackIn[w] = set(); otherIn[w] = set()
    for v in pred[w]:
      if dfs.do_isBackEdge(dfs_tree, dfs_int, v, w): redBackIn[w].add(v)
      else: otherIn[w].add(v)
    if len(redBackIn[w]) != 0 and len(otherIn[w]) > 1:
      added_nodes.add(wprime)
      added_edges.add((wprime, w))
      for v in otherIn[w]:
        added_edges.add((v, wprime))
        deleted_edges.add((v, w))
      wprime += 1
  return added_nodes, added_edges, deleted_edges
def refined_havlak_loops(root, succ, pred, dfs_tree, dfs_int, dfs_revint):
  #Havlak (TOPLAS 1997) refined forest: when a reducible and an irreducible loop share
  #a header, reroute the header's non-back entries through a synthetic preheader
  #(havlak_fix_loops -- Havlak's own transformation, cf. the paper's delta/delta'
  #figure, reproduced in lnf_tests.test_havlak_loops), then identify loops on the
  #transformed graph so the reducible loop is recovered under its original header and
  #the irreducible loop gets the preheader as its own header. Returns (header, type,
  #split) with split mapping each synthetic preheader to the original header it splits.
  #succ values may be lists (order-preserving: a rerouted edge target is replaced in
  #place, matching the paper's DFS which visits the preheader first).
  added_nodes, added_edges, deleted_edges = havlak_fix_loops(pred, dfs_tree, dfs_int, dfs_revint)
  split = {x: y for x, y in added_edges if x in added_nodes}
  if len(added_nodes) == 0:
    header, type = havlak_loops(pred, dfs_tree, dfs_int, dfs_revint)
    return header, type, split
  replace = {}
  for v, w in deleted_edges:
    for x, wt in split.items():
      if wt == w and (v, x) in added_edges: replace[(v, w)] = x
  succ2 = {x: [replace.get((x, y), y) for y in succ[x]] for x in succ}
  for x, w in split.items(): succ2[x] = [w]
  pred2 = {x: set() for x in succ2}
  for x in succ2:
    for y in succ2[x]: pred2[y].add(x)
  dfs_tree2, dfs_int2, dfs_revint2 = dfs.do_dfs([root], succ2)
  header, type = havlak_loops(pred2, dfs_tree2, dfs_int2, dfs_revint2)
  return header, type, split
def lin_havlak_loops(pred, dfs_tree, dfs_int, dfs_revint):
  #discovered, exitdisc, parents = dfs_interval(graph, root)
  #revdisc = {y: x for x, y in discovered.items()}
  #def isAncestor(x, y): return discovered[x] <= discovered[y] and discovered[y] <= exitdisc[x]
  loopParent, type = {x: 0 for x in pred}, {x: NONHEADER for x in pred}
  loopParent[0] = 0; type[0] = NONHEADER
  crossFwdEdges = {x: set() for x in pred}
  lp, rlh = graph.DisjointSet(pred), graph.DisjointSet(pred)
  preds = {x: set(filter(lambda y: dfs.do_isBackEdge(dfs_tree, dfs_int, y, x), pred[x])) for x in pred}
  for y in pred:
    for x in pred[y]:
      if dfs.do_isCrossEdge(dfs_int, x, y) or dfs.do_isAncestor(dfs_int, x, y):
        crossFwdEdges[dfs_tree.lca(x, y)].add((x, y))
  for widx in reversed(dfs_revint):
    w = dfs_revint[widx]
    if w == 0 or dfs_int[w][1] == widx: continue
    for x, y in crossFwdEdges[w]:
      preds[lp.find(y)].add(lp.find(x))
      t = loopParent[y]          
      while t != 0:
        u = rlh.find(t)
        type[u] = IRREDUCIBLE #mark u as irreducible loop header
        #print(w, x, y, t, u, loopParent[u])
        t = loopParent[u]
        if t != 0: rlh.union(t, u, True)
    loopBody = set()
    worklist = {lp.find(y) for y in preds[w] if dfs.do_isBackEdge(dfs_tree, dfs_int, y, w)} - {w}
    if w in preds[w]: type[w] = SELF
    if len(worklist) != 0: type[w] = REDUCIBLE
    while len(worklist) != 0:
      x = worklist.pop()
      loopBody.add(x)
      for z in preds[x]:
        if dfs.do_isBackEdge(dfs_tree, dfs_int, z, x): continue
        zprime = lp.find(z)
        if not zprime in loopBody and zprime != w and not zprime in worklist:
          worklist.add(zprime)
    for z in loopBody:
      loopParent[z] = w
      lp.union(w, z, True)
  return loopParent, type, rlh
def linear_havlak_loops(pred, dfs_tree, dfs_int, dfs_revint):
  return lin_havlak_loops(pred, dfs_tree, dfs_int, dfs_revint)[:2]
def reduced_havlak_loops(pred, dfs_tree, dfs_int, dfs_revint):
  #note Ramalingam omits the details in the paper for the algorithm due to lack of space
  #its identical to the information in the rlh disjoint set, however this only joins irreducible loops with a common entry
  #theoretically the minimal forest would also join irreducible loops which do not dominate each other
  loopParent, type, rlh = lin_havlak_loops(pred, dfs_tree, dfs_int, dfs_revint)
  #print(str(rlh))
  loopHeads = {}
  for x in loopParent:
    if x == 0: continue
    xprime = rlh.find(x)
    if xprime != x:
      if not xprime in loopHeads: loopHeads[xprime] = set()
      loopHeads[xprime].add(x)
    if loopParent[x] != 0:
      lp = rlh.find(loopParent[x])
      if lp != loopParent[x]: loopParent[x] = lp
  return loopParent, type, loopHeads
def havlak_to_reduced_havlak(virtual_root, succ, dfs_int, dfs_revint, dom_tree): #problem of finding only merges with common entry vertex without building the LCA forward cross edges
  #loopParent, type = linear_havlak_loops(pred, dfs_tree, dfs_int, dfs_revint)
  loopParent, type, entries = new_algo_loops(succ, dfs_int)
  loopHeads = {}
  rlh = graph.DisjointSet(succ)
  for widx in sorted(dfs_revint): #deterministic under maintained dfs_revint dicts
    x = dfs_revint[widx]
    if dfs_int[x][1] == widx: continue
    if type[x] == IRREDUCIBLE: #only irreducible loops who have parent-child relationship have the Undom property and a common entry vertex
      #if not x in loopHeads: loopHeads[x] = set()
      #loopHeads[x].add(x)        
      if loopParent[x] != 0 and type[loopParent[x]] == IRREDUCIBLE and not dom_tree.isAncestor(x, loopParent[x]) and len(set(entries[x]).intersection(entries[loopParent[x]])) != 0:
        lp = rlh.find(loopParent[x])
        if not lp in loopHeads: loopHeads[lp] = set()
        loopHeads[lp] |= {x} | (set() if not x in loopHeads else loopHeads[x])
        #print(x, lp, loopParent[x])
        rlh.union(lp, x, True)
        if x in loopHeads: del loopHeads[x]
        #x = loopParent[x]
    if loopParent[x] != 0:
      lp = rlh.find(loopParent[x])
      if lp != loopParent[x]: loopParent[x] = lp
  return loopParent, type, loopHeads
def new_algo_loops(succ, dfs_int):
  def tag_lhead(b, h):
    if b == h or h == 0: return
    cur1, cur2 = b, h
    while traversed[cur1][1] != 0:
      ih = traversed[cur1][1]
      if ih == cur2: return
      if traversed[ih][0] < traversed[cur2][0]:
        traversed[cur1][1] = cur2; cur1 = cur2; cur2 = ih
      else: cur1 = ih
    traversed[cur1][1] = cur2
  traversed = {0: [0, 0, NONHEADER]}
  reentryEdges = {}
  def trav_loops_dfs(b0, dfsp_pos):
    traversed[b0] = [dfsp_pos, 0, NONHEADER]
    for b in sorted(succ[b0], key=lambda x: dfs_int[x][0]):
      if not b in traversed:
        nh = trav_loops_dfs(b, dfsp_pos + 1)
        tag_lhead(b0, nh)
      else:
        if traversed[b][0] > 0: #mark b as loop header
          tag_lhead(b0, b)
          if b == b0 and traversed[b][2] == NONHEADER: traversed[b][2] = SELF
          elif traversed[b][2] == NONHEADER or traversed[b][2] == SELF: traversed[b][2] = REDUCIBLE
        elif traversed[b][1] == 0: pass            
        else:
          h = traversed[b][1]
          if traversed[h][0] > 0: tag_lhead(b0, h); traversed[h][2] = REDUCIBLE
          else:
            if not h in reentryEdges: reentryEdges[h] = {}
            if not b in reentryEdges[h]: reentryEdges[h][b] = set()
            reentryEdges[h][b].add(b0) #mark b and (b0, b) as re-entry
            traversed[h][2] = IRREDUCIBLE #mark loop of h as irreducible
            while traversed[h][1] != 0:
              h = traversed[h][1]
              if traversed[h][0] > 0: tag_lhead(b0, h); traversed[h][2] = REDUCIBLE; break
              traversed[h][2] = IRREDUCIBLE #mark loop of h as irreducible
              if not h in reentryEdges: reentryEdges[h] = {}
              if not b in reentryEdges[h]: reentryEdges[h][b] = set()
              reentryEdges[h][b].add(b0) #mark b and (b0, b) as re-entry
    traversed[b0][0] = 0
    return traversed[b0][1]
  for source in sorted(succ, key=lambda x: dfs_int[x][0]):
    if source != 0 and not source in traversed: trav_loops_dfs(source, 1)
  return {x: traversed[x][1] for x in traversed}, {x: traversed[x][2] for x in traversed}, reentryEdges #, loopHeaded(0)

def sreedhar_gao_lee_loops(pred, dfs_tree, dfs_int, dom_tree):
  def reachUnder(header, worklist):
    loopBody = set()
    while len(worklist) != 0:
      y = worklist.pop()
      loopBody.add(y)
      for z in pred[y] | (set.union(*(pred[z] for z in loopHeaders[y])) if y in loopHeaders else set()):
        zprime = lp.find(z)
        if not dfs.do_isAncestor(dfs_int, header, zprime): pass
        elif zprime != header and not zprime in loopBody and not zprime in worklist:
          worklist.add(zprime)
    return loopBody
  levels = dom_tree.treeByLevel()
  lp = graph.DisjointSet(pred)
  loopParent, loopType, loopHeaders = {x: 0 for x in pred}, {x: NONHEADER for x in pred}, {}
  for i in range(len(levels) - 1, -1, -1):
    irreducible = False
    for n in levels[i]:
      bjEdges = set()
      for m in {lp.find(z) for z in pred[n]}:
        if m == n: loopType[n] = SELF
        elif dominators.isCrossJEdge(dom_tree, m, n) and dfs.do_isBackEdge(dfs_tree, dfs_int, m, n): irreducible = True
        elif dominators.isBackJEdge(dom_tree, m, n): bjEdges.add(m)
      if len(bjEdges) != 0:
        r = reachUnder(n, bjEdges)
        loopType[n] = REDUCIBLE
        for x in r: loopParent[x] = n; lp.union(n, x, True)
    if irreducible:
      subgraph = {}
      for l in range(i, len(levels)):
        for n in levels[l]:
          nprime = lp.find(n)
          subgraph[nprime] = {lp.find(z) for z in pred[nprime] | (set.union(*(pred[z] for z in loopHeaders[nprime])) if nprime in loopHeaders else set())}
      subgraph = {n: list(filter(lambda x: n != x and x in subgraph, subgraph[n])) for n in subgraph}
      for x in sccreach.tarjan_scc(subgraph):
        if len(x) == 1: continue
        header = min(x, key=lambda z: dfs_int[z][0])
        loopType[header] = IRREDUCIBLE
        loopHeaders[header] = set(filter(lambda z: z != header, x))
        for z in loopHeaders[header]:
          loopType[z] = IRREDUCIBLE
          lp.union(header, z, True)
  return loopParent, loopType, loopHeaders
def modified_sreedhar_gao_lee_loops(pred, dfs_tree, dfs_int, dom_tree):
  def findLoop(header, worklist):
    if len(worklist) != 0:
      loopType[header] = REDUCIBLE
      loopBody = set() #{header}
      while len(worklist) != 0:
        y = worklist.pop()
        loopBody.add(y)
        processed[y] = True
        for z in pred[y] | (loopEntries[y] if y in loopEntries else set()):
          zprime = lp.find(z)
          if not dfs.do_isAncestor(dfs_int, header, zprime):
            loopType[header] = IRREDUCIBLE
            if not header in loopEntries: loopEntries[header] = set()
            loopEntries[header].add(zprime)
          elif zprime != header and not zprime in loopBody and not zprime in worklist:
            worklist.add(zprime)
      if loopType[header] == IRREDUCIBLE: loopHeaders[header] = loopBody
      for z in loopBody: #collapse loopBody into loopRep
        if loopType[header] == IRREDUCIBLE: loopType[z] = IRREDUCIBLE
        else: loopParent[z] = header
        lp.union(header, z, True)
  levels = dom_tree.treeByLevel()
  loopParent, loopType, processed = {x: 0 for x in pred}, {x: NONHEADER for x in pred}, {x: False for x in pred}
  loopHeaders, loopEntries = {}, {}
  lp = graph.DisjointSet(pred)
  for i in range(len(levels) - 1, -1, -1):
    for n in levels[i]:
      w = {lp.find(m) for m in pred[n] if dfs.do_isBackEdge(dfs_tree, dfs_int, m, n) and dom_tree.isAncestor(m, n)}
      if n in w: loopType[n] = SELF
      findLoop(n, w - {n})
    for n in sorted(levels[i], key=lambda x: dfs_int[x][0]):
      if not processed[n]:
        w = {lp.find(m) for m in pred[n] if dfs.do_isBackEdge(dfs_tree, dfs_int, m, n) and not dom_tree.isAncestor(m, n)}
        findLoop(n, w - {n})
  return loopParent, loopType, loopHeaders
def steensgaard_loops(virtual_root, pred, dfs_int):
  loopParent, loopType, loopEntries = {}, {}, {}
  def scc_loops(subg, parent):
    #print(subg, sccreach.tarjan_scc(subg))
    for scc in sccreach.tarjan_scc(subg):
      if len(scc) == 1:
        if scc[0] != parent:
          loopParent[scc[0]] = parent
          loopType[scc[0]] = SELF if scc[0] in subg[scc[0]] else NONHEADER
      else:
        entries = {}
        for x in scc:
          e = {z for z in subg[x] if not z in scc}
          if len(e) != 0: entries[x] = e
        #print(entries, scc)
        if len(entries) == 0:
          if virtual_root in scc: entries[virtual_root] = set()
          else:
            for x in scc:
              if x != parent:
                loopParent[x] = parent
                loopType[x] = SELF if x in subg[x] else NONHEADER
            continue
        if len(entries) != 1:
          header = min(entries, key=lambda z: dfs_int[z][0])
          #reduciblepart = {z for z in subg[header] if z in scc}
          loopParent[header] = parent
          loopType[header] = IRREDUCIBLE
          for x in entries:
            if x == header: continue
            loopParent[x] = virtual_root
            loopType[x] = IRREDUCIBLE
          loopEntries[header] = entries
        else:
          header = next(iter(entries))
          loopParent[header] = parent
          loopType[header] = REDUCIBLE
        nextgraph = {}
        #print(scc, entries)
        for x in scc:
          #if not x in entries:
          nextgraph[x] = {z for z in subg[x] if z in scc} if not x in entries else set() #if x != header else {z for z in subg[x] if z in scc and not dfs.do_isBackEdge(dfs_tree, dfs_int, z, x)} #if x != header else set()
        scc_loops(nextgraph, header)
  scc_loops(pred, 0)
  return loopParent, loopType, loopEntries

def modified_sreedhar_gao_lee_steensgaard_loops(graph, root): pass
