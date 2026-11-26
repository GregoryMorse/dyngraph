"""Dynamic LNF for arbitrary (irreducible) flowgraphs under the Havlak definition:
single-edge incremental/decremental maintenance of loopheaders/looptypes/loopcounts
and loopentries (re-entry edges, matching new_algo_loops). Split from root lnf.py.
M1 note: the dormant havlak_reparent_irreducibles variants (old lnf.py:322-357,
676-722) were deleted -- proven incorrect when enabled (SPECLNF.md F1).
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
import dfs
from lnf_common import NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF
from lnf_red import do_inc_reducible_tarjan_lnf, do_dec_reducible_tarjan_lnf

#instrumentation for SPECLNF.md M5 benchmarks: dec reparent scan-strategy counters
reparent_stats = {"fast": 0, "moved": 0, "slow": 0, "scanned": 0}
#instrumentation for the cost analysis: inner-record examinations performed by
#propagate_irreducible's inheritance scan (each stored (entry, pred) incidence
#of the source group filtered once per call level)
propagate_stats = {"examined": 0}
#optional probe hook (lnf_audit/probe_repair_pass.py): when set to a dict, the
#repair passes record their Phase-1 candidate sets into it ("inc_allentries" /
#"dec_allentries"); zero cost when None
reparent_debug = None

def inc_havlak_lnf(x, y, succ, pred, dfs_tree, dfs_int, loopcounts, loopheaders, looptypes, loopentries):
  def find_loop_head(x, head):
    xs = x
    while loopheaders[xs] != 0 and not dfs.do_isAncestor(dfs_int, loopheaders[xs], head): xs = loopheaders[xs] #dfs_int[loopheaders[xt]][0] > dfs_int[yt][0]:
    return xs
  def loop_preds(x, head):
    xs = find_loop_head(x, head)
    worklist = {xs}
    for xt in set.union(pred[x], *(loopentries[xs][z] for z in loopentries[xs]) if xs in loopentries else set()):
      if xt == x or dfs.do_isBackEdge(dfs_tree, dfs_int, xt, x): continue
      xprime = find_loop_head(xt, head)
      if not dfs.do_isAncestor(dfs_int, head, xprime): continue
      if xprime != head: worklist.add(xprime)
    return worklist
  def loop_preds_actual(x, head):
    worklist = {}
    for z, zt in ({x: pred[x], **loopentries[x]} if x in loopentries else {x: pred[x]}).items():
      for xt in zt:
        if xt == z or dfs.do_isBackEdge(dfs_tree, dfs_int, xt, z): continue
        xprime = find_loop_head(xt, head)
        if xprime != head:
          if not xprime in worklist: worklist[xprime] = set()
          worklist[xprime].add((xt, z))
    return worklist
  def propogate_irreducible(head, v, w):
    #print("Propogate", head, v, w, loopentries)
    while head != 0 and not dfs.do_isAncestor(dfs_int, head, w):
      if looptypes[head] != IRREDUCIBLE:
        if looptypes[head] != NONHEADER: loopcounts[1 if looptypes[head] == REDUCIBLE else 0] -= 1
        looptypes[head] = IRREDUCIBLE
        loopcounts[2] += 1
      if not head in loopentries: loopentries[head] = dict()
      if not v in loopentries[head]: loopentries[head][v] = set()
      if w in loopentries[head][v]: return
      loopentries[head][v].add(w)
      if v in loopentries:
        propagate_stats["examined"] += sum(len(s) for s in loopentries[v].values())
        for e in loopentries[v]:
          preds = {f for f in loopentries[v][e] if not dfs.do_isAncestor(dfs_int, head, f)}
          if len(preds) != 0:
            if not e in loopentries[head]: loopentries[head][e] = set()
            loopentries[head][e] |= preds
      head = loopheaders[head]
    return head
  def reparent_irreducibles(top):
    def loop_preds_actual(x, head):
      worklist = {}
      for z, zt in ({x: pred[x], **loopentries[x]} if x in loopentries else {x: pred[x]}).items():
        for xt in zt:
          if xt == z or dfs.do_isBackEdge(dfs_tree, dfs_int, xt, z): continue
          xprime = find_loop_head_partial(xt, head)
          #print(x, head, z, xt, xprime)
          if xprime != head:
            if not xprime in worklist: worklist[xprime] = set()
            worklist[xprime].add((xt, z))
      return worklist
    def find_loop_head_partial(x, head):
      xs = x
      while loopheaders[xs] != 0 and not dfs.do_isAncestor(dfs_int, loopheaders[xs], head):
        if loopheaders[xs] in corrected and not xs in loopbody:
          #normalized read (paper lem:normclimb): lift the dangling vertex along its
          #committed chain past corrected stages; if the first non-corrected element
          #lies strictly inside the rebuild it is the vertex's innermost surviving
          #stage -- read through it rather than popping the vertex bare
          o = loopheaders[xs]
          while o in corrected: o = loopheaders[o]
          if reparent_debug is not None:
            reparent_debug.setdefault("climb_fires", []).append(("inc", xs, o, head))
          if o != 0 and o != head and dfs.do_isAncestor(dfs_int, head, o):
            xs = o
            continue
          break
        xs = loopheaders[xs]
      return xs
    #nonlocal x, y
    #print(x, y, top, loopheaders, loopentries)
    allentries, worklists = set(), {}
    for head in sorted(dfs_tree.subTree(top), key=lambda v: dfs_int[v][0]):
      #if head in allentries: continue
      if head in loopentries:
        for v in loopentries[head]:
          t = {w for w in loopentries[head][v] if dfs.do_isAncestor(dfs_int, head, w)}
          if len(t) != 0:
            allentries |= {head} | t
          if dfs.do_isAncestor(dfs_int, head, v): continue
          lca = dfs_tree.lca(head, v)
          allentries |= {head, v} | dfs_tree.allAncestors(head, lca) | dfs_tree.allAncestors(v, lca)
      if loopheaders[head] != 0 and not dfs.do_isAncestor(dfs_int, loopheaders[head], head):
        lca = dfs_tree.lca(head, loopheaders[head])
        allentries |= {head, loopheaders[head]} | dfs_tree.allAncestors(head, lca) | dfs_tree.allAncestors(loopheaders[head], lca)
      #else:
        #worklist = {z for z in pred[head] if z != head and dfs.do_isBackEdge(dfs_tree, dfs_int, z, head)}
        #if looptypes[head] == REDUCIBLE or looptypes[head] == IRREDUCIBLE:
        #  if len(worklist) == 0:
        #    allentries.add(head)
        #    if head in loopentries:
        #      allentries |= {v for w in loopentries[head] for v in loopentries[head][w] if dfs.do_isAncestor(dfs_int, top, v)}
        #elif len(worklist) != 0: allentries.add(head)
    #print(top, allentries)
    if reparent_debug is not None: reparent_debug["inc_allentries"] = set(allentries)
    for w in sorted(allentries, key=lambda v: dfs_int[v][0]):
      worklist = {z for z in pred[w] if z != w and dfs.do_isBackEdge(dfs_tree, dfs_int, z, w)}
      toploop = loopheaders[w]
      if toploop != 0: lca = dfs_tree.lca(w, toploop)
      while toploop != 0 and not dfs.do_isAncestor(dfs_int, toploop, lca): toploop = loopheaders[toploop]
      if toploop in allentries: toploop = loopheaders[toploop]
      loopheaders[w] = toploop
      if len(worklist) != 0:
        if looptypes[w] != REDUCIBLE:
          if looptypes[w] != NONHEADER: loopcounts[0 if looptypes[w] == SELF else 2] -= 1
          looptypes[w] = REDUCIBLE
          loopcounts[1] += 1
        worklists[w] = worklist
        if w in loopentries: del loopentries[w]
      elif looptypes[w] == REDUCIBLE or looptypes[w] == IRREDUCIBLE:
        loopcounts[1 if looptypes[w] == REDUCIBLE else 2] -= 1
        looptypes[w] = NONHEADER if not w in succ[w] else SELF; worklists[w] = worklist
        if w in succ[w]: loopcounts[0] += 1
        if w in loopentries: del loopentries[w]
    if reparent_debug is not None:
      reparent_debug["inc_phase2"] = (dict(loopheaders),
                                      {w: set(ws) for w, ws in worklists.items()})
    loopbody, corrected = set(), set()
    for w in sorted(worklists.keys(), key=lambda v: dfs_int[v][0], reverse=True):
      #if len(worklists[w]) == 0 and not loopheaders[w] in worklists: continue
      worklist = {find_loop_head_partial(z, w) for z in worklists[w]}
      while len(worklist) != 0:
        v = worklist.pop()
        loopheaders[v] = w
        if v in loopentries:
          loopentries[v] = {z: {q for q in pred[z] if not dfs.do_isAncestor(dfs_int, v, q)} for z, zt in loopentries[v].items() if dfs.do_isAncestor(dfs_int, v, z)}
        for yt, ypreds in loop_preds_actual(v, w).items():
          if not dfs.do_isAncestor(dfs_int, w, yt):
            for e, f in ypreds: propogate_irreducible(w, f, e)
          elif yt != w and not yt in loopbody: worklist.add(yt)
        loopbody.add(v)
      corrected.add(w)
    if reparent_debug is not None:
      reparent_debug["inc_phase3"] = (dict(loopheaders), set(loopbody), set(corrected))
    #phase 4 (insertion): stale-pointer normalization sweep (paper thm:r5ins).
    #A vertex whose stage dissolved without the vertex being re-claimed -- its
    #innermost surviving stage is value-unchanged, hence never rebuilt -- still
    #points at a corrected header.  Every such vertex lies inside the scanned
    #subtree (it was in its dissolved stage's pre-state subtree and re-hangs
    #stay inside T'(y) by D3'), so a direct scan suffices; the lift lands on
    #the first non-corrected element of its committed chain -- its innermost
    #surviving stage.  A value-unchanged landing stage keeps its records
    #verbatim, so the lift is pointer-only (no record discharge, unlike the
    #deletion side's Phase 4 where records can die).
    for v in dfs_tree.subTree(top):
      if not v in loopbody and loopheaders[v] in corrected:
        o = loopheaders[v]
        while o in corrected: o = loopheaders[o]
        loopheaders[v] = o
    if reparent_debug is not None:
      reparent_debug["inc_phase4"] = dict(loopheaders)
  if loopcounts[2] == 0:
    try:
      do_inc_reducible_tarjan_lnf(x, y, pred, dfs_tree, dfs_int, loopcounts, loopheaders, looptypes)
      return
    except ValueError: pass
  if x == y:
    if looptypes[x] == NONHEADER: looptypes[x] = SELF; loopcounts[0] += 1
    return
  if (dfs.do_isForwardEdge(dfs_tree, dfs_int, x, y) or dfs.do_isCrossEdge(dfs_int, x, y)) and loopheaders[y] == 0: return #forward edges are trivial case
  if dfs.do_isForwardEdge(dfs_tree, dfs_int, x, y) and loopheaders[y] != 0:
    propogate_irreducible(loopheaders[y], y, x)
    return
  if dfs.do_isBackEdge(dfs_tree, dfs_int, x, y):
    head, worklist = y, loop_preds(x, y)
  elif dfs.do_isCrossEdge(dfs_int, x, y) and loopheaders[y] != 0:
    #print("Cross Edge", x, y, loopheaders[y])
    head = propogate_irreducible(loopheaders[y], y, x)
    if head == 0: return
    worklist = loop_preds(x, head)
  elif dfs_tree.pred[y] == x:
    reparent_irreducibles(y)
    head = x
    while not head is None and head != 0:
      b = {find_loop_head(z, head) for z in pred[head] if z != head and dfs.do_isBackEdge(dfs_tree, dfs_int, z, head) and (loopheaders[z] == 0 or dfs.do_isAncestor(dfs_int, head, find_loop_head(z, head)))}
      #print(head, b, pred[head], {find_loop_head(z, head) for z in pred[head] if dfs.do_isBackEdge(dfs_tree, dfs_int, z, head) and z != head})
      if len(b) != 0:
        worklist = b
        break
      head = dfs_tree.pred[head]
    if head is None or head == 0: return
    h = head
    while not h is None:
      if h in loopentries:
        #print(head, h, loopentries[h])
        #loopentries[h] -= {v} | (loopentries[v] if v in loopentries else set())
        #loopentries[h] = {e: set() for e in loopentries[h] if any(not dfs.do_isAncestor(dfs_int, h, f) for f in pred[e] if f != e and not dfs.do_isBackEdge(dfs_tree, dfs_int, f, e))}
        loopentries[h] = {e: f for e, f in ((e, {f for f in loopentries[h][e] if not dfs.do_isAncestor(dfs_int, h, f)}) for e in loopentries[h]) if len(f) != 0}
        #for e in loopentries[h].copy():
        #  loopentries[h][e] = 
        #  if len(loopentries[h][e]) == 0: del loopentries[h][e]
        if len(loopentries[h]) == 0:
          del loopentries[h]
          if looptypes[h] == IRREDUCIBLE: looptypes[h] = REDUCIBLE; loopcounts[2] -= 1; loopcounts[1] += 1
      h = dfs_tree.pred[h] #if loopheaders[h] == 0 else loopheaders[h]
  #print(head, worklist, loopheaders[head], loopheaders, loopentries)
  #claimed: global single-pop set for the ascending closure (paper lem:kappa).
  #Re-pops are exact no-ops -- during one level the climbs' stop predicate is
  #invariant and the popped vertex's predecessors and records are static, so
  #loop_preds_actual is constant -- and a vertex claimed at one level is never
  #a worklist key at any higher level (its entry lifts through to its claiming
  #stage), so one set serves the whole ladder.
  claimed = set()
  while True:
    if looptypes[head] == NONHEADER or looptypes[head] == SELF:
      if looptypes[head] == SELF: loopcounts[0] -= 1
      looptypes[head] = REDUCIBLE
      loopcounts[1] += 1
    while len(worklist) != 0:
      v = worklist.pop()
      if v in claimed: continue
      claimed.add(v)
      loopheaders[v] = head
      """
      if v in loopentries:
        for e in loopentries[v]:
          for f in loopentries[v][e]:
            if e != f and not dfs.do_isBackEdge(dfs_tree, dfs_int, f, e):
              propogate_irreducible(head, e, f)
      """
      for w, wpreds in loop_preds_actual(v, head).items():
        #print(head, v, w)
        if not dfs.do_isAncestor(dfs_int, head, w):
          for e, f in wpreds: propogate_irreducible(head, f, e)
        elif w != head: worklist.add(w) #and loopheaders[w] != head
    if dfs.do_isBackEdge(dfs_tree, dfs_int, x, y) or dfs.do_isCrossEdge(dfs_int, x, y):
      if loopheaders[head] == 0: break
      worklist = loop_preds(head, loopheaders[head])
      head = loopheaders[head]
    elif dfs_tree.pred[y] == x:
      head = dfs_tree.pred[head]
      while not head is None and head != 0:
        b = {find_loop_head(z, head) for z in pred[head] if z != head and dfs.do_isBackEdge(dfs_tree, dfs_int, z, head) and (loopheaders[z] == 0 or dfs.do_isAncestor(dfs_int, head, find_loop_head(z, head)))}
        if len(b) != 0:
          worklist = b
          break
        head = dfs_tree.pred[head]
      if head is None or head == 0: break
    else: break
    #print(head, worklist)

def dec_havlak_lnf(x, y, is_forward_edge, succ, pred, dfs_tree, dfs_int, loopcounts, loopheaders, looptypes, loopentries, cur_edge=None, moved=None):
  #cur_edge (optional): the dfs.do_classify_edge class of (x, y) on the PRE-removal DFS.
  #moved (optional): for a tree-edge removal, the PRE-removal dfs_tree.subTree(y) — the
  #exact set of nodes whose tree parent dfs.do_dec_remove_edge_dfs may change (its vc).
  #Both enable the SPECLNF.md M5(a) change-bounded scan in reparent_irreducibles.
  def find_loop_head(x, head):
    xs = x
    while loopheaders[xs] != 0 and not dfs.do_isAncestor(dfs_int, loopheaders[xs], head): xs = loopheaders[xs]
    return xs
  def loop_preds(x, head):
    xs = find_loop_head(x, head)
    worklist = {xs}
    for xt in set.union(pred[x], *(loopentries[xs][z] for z in loopentries[xs]) if xs in loopentries else set()):
      if xt == x or dfs.do_isBackEdge(dfs_tree, dfs_int, xt, x): continue
      xprime = find_loop_head(xt, head)
      if not dfs.do_isAncestor(dfs_int, head, xprime): continue
      if xprime != head: worklist.add(xprime)
    return worklist
  def loop_preds_actual(x, head, oldhead, loopbody):
    worklist = {}
    for z, zt in ({x: pred[x], **loopentries[x]} if x in loopentries else {x: pred[x]}).items():
      if (z != x and head != oldhead or x == oldhead) and head != 0 and not find_loop_head(z, oldhead) in loopbody: continue
      for xt in zt:
        if xt == z or dfs.do_isBackEdge(dfs_tree, dfs_int, xt, z): continue
        xprime = find_loop_head(xt, oldhead)
        if xprime in loopbody and head == 0: continue
        if xprime in loopbody: xprime = find_loop_head(xprime, head)
        #print(x, head, oldhead, z, xt, xprime)
        if xprime != head:
          if not xprime in worklist: worklist[xprime] = set()
          worklist[xprime].add(z)
    return worklist
  def unpropogate_irreducible(head, v, w, propogate=True):
    #print("Propogate", head, v, w, loopentries)
    #print(head, v, w, loopheaders)
    while head != 0 and head in loopentries and (not propogate or loopheaders[find_loop_head(v, head)] != head): # and (w == 0 or not dfs.do_isAncestor(dfs_int, head, w)):
      #print(head, v, w)
      if v in loopentries[head]:
        if w in loopentries[head][v]:
          loopentries[head][v].remove(w)
        if len(loopentries[head][v]) == 0: del loopentries[head][v]
      if propogate and v in loopentries:
        for e in loopentries[v]:
          #if all(dfs.do_isAncestor(dfs_int, head, f) for f in pred[e] if f != e and not dfs.do_isBackEdge(dfs_tree, dfs_int, f, e)):
          if e in loopentries[head]: del loopentries[head][e]
      if len(loopentries[head]) == 0:
        del loopentries[head]
        if looptypes[head] == IRREDUCIBLE: looptypes[head] = REDUCIBLE; loopcounts[2] -= 1; loopcounts[1] += 1
      head = loopheaders[head]
    return head
  def propogate_irreducible(head, v, w):
    #print("Propogate", head, v, w, loopentries)
    while head != 0 and not dfs.do_isAncestor(dfs_int, head, w):
      if looptypes[head] != IRREDUCIBLE:
        if looptypes[head] != NONHEADER: loopcounts[1 if looptypes[head] == REDUCIBLE else 0] -= 1
        looptypes[head] = IRREDUCIBLE
        loopcounts[2] += 1
      if not head in loopentries: loopentries[head] = dict()
      if not v in loopentries[head]: loopentries[head][v] = set()
      if w in loopentries[head][v]: return
      loopentries[head][v].add(w)
      if v in loopentries:
        propagate_stats["examined"] += sum(len(s) for s in loopentries[v].values())
        for e in loopentries[v]:
          preds = {f for f in loopentries[v][e] if not dfs.do_isAncestor(dfs_int, head, f)}
          if len(preds) != 0:
            if not e in loopentries[head]: loopentries[head][e] = set()
            loopentries[head][e] |= preds
      head = loopheaders[head]
    return head
  def reparent_irreducibles(top, x):
    def loop_preds_actual(x, head):
      worklist = {}
      for z, zt in ({x: pred[x], **loopentries[x]} if x in loopentries else {x: pred[x]}).items():
        for xt in zt:
          if xt == z or dfs.do_isBackEdge(dfs_tree, dfs_int, xt, z): continue
          xprime = find_loop_head_partial(xt, head) if head != 0 else xt
          #print(x, head, z, xt, xprime)
          if xprime != head:
            if not xprime in worklist: worklist[xprime] = set()
            worklist[xprime].add((xt, z))
      return worklist
    def find_loop_head_partial(x, head):
      xs = x
      while loopheaders[xs] != 0 and not dfs.do_isAncestor(dfs_int, loopheaders[xs], head):
        if loopheaders[xs] in corrected and not xs in loopbody:
          #normalized read (paper lem:normclimb): lift the dangling vertex along its
          #committed chain past corrected stages; if the first non-corrected element
          #lies strictly inside the rebuild it is the vertex's innermost surviving
          #stage -- read through it rather than popping the vertex bare
          o = loopheaders[xs]
          while o in corrected: o = loopheaders[o]
          if reparent_debug is not None:
            reparent_debug.setdefault("climb_fires", []).append(("dec", xs, o, head))
          if o != 0 and o != head and dfs.do_isAncestor(dfs_int, head, o):
            xs = o
            continue
          break
        xs = loopheaders[xs]
      return xs
    #nonlocal x, y
    #print(x, y, top, loopheaders, loopentries)
    allentries, worklists = set(), {}
    #SPECLNF.md M5(a) change-bounded scan. Non-tree removal: the DFS jungle is untouched
    #(dfs.do_dec_remove_edge_dfs no-ops unless dfs_tree.pred[y] == x), so the transient
    #non-ancestor-header condition cannot fire anywhere (I2a still holds globally) and
    #loopentries is its own candidate index for the entry-record conditions. Tree
    #removal: only nodes in the pre-removal subTree(y) (= vc in do_dec_remove_edge_dfs)
    #can change tree parent, and by pre-op I2a any body node of a moved header lies in
    #that subtree too, so every non-ancestor-header hit is inside `moved`; entry-record
    #hits still need head in loopentries. Both candidate sets are filtered to
    #subTree(top) exactly as the full scan would, so the hit sets are identical.
    if not cur_edge is None and cur_edge != dfs.TREE_EDGE:
      scan = sorted((h for h in loopentries if dfs.do_isAncestor(dfs_int, top, h)), key=lambda v: dfs_int[v][0])
      reparent_stats["fast"] += 1
    elif not moved is None:
      scan = sorted({v for v in moved if dfs.do_isAncestor(dfs_int, top, v)} | {h for h in loopentries if dfs.do_isAncestor(dfs_int, top, h)}, key=lambda v: dfs_int[v][0])
      reparent_stats["moved"] += 1
    else:
      scan = sorted(dfs_tree.subTree(top), key=lambda v: dfs_int[v][0])
      reparent_stats["slow"] += 1
    reparent_stats["scanned"] += len(scan)
    for head in scan:
      #if head in allentries: continue
      if head in loopentries:
        for v in loopentries[head]:
          t = {w for w in loopentries[head][v] if dfs.do_isAncestor(dfs_int, head, w)}
          if len(t) != 0:
            allentries |= {head} | t
          if dfs.do_isAncestor(dfs_int, head, v): continue
          lca = dfs_tree.lca(head, v)
          allentries |= {head, v} | dfs_tree.allAncestors(head, lca) | dfs_tree.allAncestors(v, lca)
      if not dfs.do_isAncestor(dfs_int, loopheaders[head], head):
        lca = dfs_tree.lca(head, loopheaders[head])
        allentries |= {head, loopheaders[head]} | dfs_tree.allAncestors(head, lca) | dfs_tree.allAncestors(loopheaders[head], lca)
      #else:
        #worklist = {z for z in pred[head] if dfs.do_isBackEdge(dfs_tree, dfs_int, z, head) and z != head}
        #if looptypes[head] == REDUCIBLE or looptypes[head] == IRREDUCIBLE:
        #  if len(worklist) == 0:
        #    allentries.add(head)
        #    if head in loopentries:
        #      allentries |= {v for w in loopentries[head] for v in loopentries[head][w] if dfs.do_isAncestor(dfs_int, top, v)}
        #elif len(worklist) != 0: allentries.add(head)
    if reparent_debug is not None: reparent_debug["dec_allentries"] = set(allentries)
    for w in sorted(allentries, key=lambda v: dfs_int[v][0]):
      worklist = {z for z in pred[w] if dfs.do_isBackEdge(dfs_tree, dfs_int, z, w) and z != w}
      toploop = loopheaders[w]
      if toploop != 0: lca = dfs_tree.lca(w, toploop)
      while toploop != 0 and not dfs.do_isAncestor(dfs_int, toploop, lca): toploop = loopheaders[toploop]
      if toploop in allentries: toploop = loopheaders[toploop]
      loopheaders[w] = toploop
      if len(worklist) != 0:
        if looptypes[w] != REDUCIBLE:
          if looptypes[w] != NONHEADER: loopcounts[0 if looptypes[w] == SELF else 2] -= 1
          looptypes[w] = REDUCIBLE
          loopcounts[1] += 1
        worklists[w] = worklist
        if w in loopentries: del loopentries[w]
      elif looptypes[w] == REDUCIBLE or looptypes[w] == IRREDUCIBLE:
        loopcounts[1 if looptypes[w] == REDUCIBLE else 2] -= 1
        looptypes[w] = NONHEADER if not w in succ[w] else SELF; worklists[w] = worklist
        if w in succ[w]: loopcounts[0] += 1
        if w in loopentries: del loopentries[w]
    if reparent_debug is not None:
      reparent_debug["dec_phase2"] = (dict(loopheaders),
                                      {w: set(ws) for w, ws in worklists.items()})
    if len(allentries) == 0: return
    loopbody, corrected = set(), set()
    for w in sorted(worklists.keys(), key=lambda v: dfs_int[v][0], reverse=True):
      #if len(worklists[w]) == 0 and not loopheaders[w] in worklists: continue
      worklist = {find_loop_head_partial(z, w) for z in worklists[w]}
      while len(worklist) != 0:
        v = worklist.pop()
        loopheaders[v] = w
        if v in loopentries:
          loopentries[v] = {z: {q for q in pred[z] if not dfs.do_isAncestor(dfs_int, v, q)} for z, zt in loopentries[v].items() if dfs.do_isAncestor(dfs_int, v, z)}
        for yt, ypreds in loop_preds_actual(v, w).items():
          if not dfs.do_isAncestor(dfs_int, w, yt):
            for e, f in ypreds: propogate_irreducible(w, f, e)
          elif yt != w and not yt in loopbody: worklist.add(yt)
        loopbody.add(v)
      corrected.add(w)
    #print(allentries, worklists, loopbody, corrected)
    if reparent_debug is not None:
      reparent_debug["dec_phase3"] = (dict(loopheaders), set(loopbody), set(corrected))
    #phase 4 sweeps the lifted backward cones of the deletion source AND of the
    #re-hung vertices: a stale vertex's dead membership witness either used the
    #deleted edge (its prefix reaches x) or passed through a departed mover
    #(its prefix reaches that mover), so seeding with both makes the sweep
    #provably complete (paper thm:r5(iii)); extra visits are no-ops under the
    #staleness guard below
    worklist, notloopbody = {x} | ({v for v in moved if dfs.do_isAncestor(dfs_int, top, v)} if moved is not None else set()), set()
    while len(worklist) != 0:
      v = worklist.pop()
      if not v in loopbody and loopheaders[v] in corrected: #v != find_loop_head(x, top) and loopheaders[v] != top:
        o = loopheaders[v]
        while o in corrected: o = loopheaders[o]
        loopheaders[v] = o #top
        if o in loopentries:
          for e, f in [(e, f) for e in loopentries[o] if o in loopentries and e in loopentries[o] for f in loopentries[o][e]]:
            unpropogate_irreducible(o, e, f)
      notloopbody.add(v)
      for w, wpreds in loop_preds_actual(v, 0).items():
        if dfs.do_isAncestor(dfs_int, w, top): continue
        elif w != top and not w in notloopbody: worklist.add(w)
    if reparent_debug is not None:
      reparent_debug["dec_phase4"] = (dict(loopheaders), set(notloopbody))
  if loopcounts[2] == 0:
    try:
      do_dec_reducible_tarjan_lnf(x, y, is_forward_edge, pred, dfs_tree, dfs_int, loopcounts, loopheaders, looptypes, moved=moved)
      return
    except ValueError: pass #deletion induces irreducibility: fall through to Havlak
      #(the reducible routine raises before mutating, so state is intact here)
  #else:
  #  loopheaders, looptypes, loopentries = new_algo_loops(succ, dfs_int)
  #  return
  if x == y:
    if looptypes[x] == SELF: looptypes[x] = NONHEADER; loopcounts[0] -= 1
    return
  #if loopheaders[x] == 0 and looptypes[x] != IRREDUCIBLE: return
  #if isForwardEdge(x, y) and loopheaders[y] == 0 and looptypes[y] != REDUCIBLE and looptypes[y] != IRREDUCIBLE: return
  if (is_forward_edge or dfs.do_isBackCrossEdge(dfs_int, x, y)) and loopheaders[y] == 0: return
  #print("Delete", x, y)
  #elif loopheaders[x] == 0: return
  if is_forward_edge:
    head = loopheaders[y]
    while head != 0 and not dfs.do_isAncestor(dfs_int, head, x):
      #if all(dfs.do_isAncestor(dfs_int, head, f) for f in pred[y] if f != y and not dfs.do_isBackEdge(dfs_tree, dfs_int, f, y)):
      unpropogate_irreducible(head, y, x, False)
      head = loopheaders[head]
    return
  if dfs.do_isBackCrossEdge(dfs_int, x, y):
    head = loopheaders[y]
    while head != 0 and not dfs.do_isAncestor(dfs_int, head, x):
      #if all(dfs.do_isAncestor(dfs_int, head, f) for f in pred[y] if f != y and not dfs.do_isBackEdge(dfs_tree, dfs_int, f, y)):
      unpropogate_irreducible(head, y, x, False)
      head = loopheaders[head]
    if head == 0: return
    worklist = loop_preds(x, head)
  elif y == loopheaders[x]: #back edge removed
    head, worklist = y, {x}
    if x in loopentries:
      worklist |= {find_loop_head(p, head) for z in loopentries[x] for p in pred[z]}
  elif x == loopheaders[y] or not dfs.do_isBackEdge(dfs_tree, dfs_int, x, y): #tree or forward or cross edge removed
    #print("Tree edge", loopentries)
    #loopheaders, looptypes, loopentries = new_algo_loops(succ, dfs_int)
    #return
    head = dfs_tree.lca(x, y)
    reparent_irreducibles(head, x)
    if head == 0: return
    worklist = {find_loop_head(x, head)}
    #print(x, loopheaders[y], head, worklist)
  else: #tree or back edge removed
    #if dfs.do_isForwardEdge(dfs_tree, dfs_int, x, y) or dfs.do_isForwardCrossEdge(dfs_int, x, y):
    #  loopheaders, looptypes, loopentries, _ = new_algo_loops(succ, dfs_int)
    #  return
    parentx, s = [], x #compute nearest common ancestor
    while s != 0: parentx.append(s); s = loopheaders[s]
    head = y
    while head != 0 and not head in parentx: head = loopheaders[head]
    #if head == 0: return
    #xt = x
    #while xt != 0 and loopheaders[xt] != head: xt = loopheaders[xt]
    #worklist = {xt}
    worklist = {find_loop_head(x, head)}
  wl = {v for v in (find_loop_head(z, head) for z in pred[head] if dfs.do_isBackEdge(dfs_tree, dfs_int, z, head) and z != head) if loopheaders[v] == head}
  if len(wl) == 0 and (looptypes[head] == REDUCIBLE or looptypes[head] == IRREDUCIBLE):
    loopcounts[1 if looptypes[head] == REDUCIBLE else 2] -= 1
    looptypes[head] = SELF if head in pred[head] else NONHEADER
    if head in pred[head]: loopcounts[0] += 1
  #print(head, wl, worklist)
  newhead = head
  loopbody = set()
  while True:
    while len(wl) != 0:
      v = wl.pop()
      if loopheaders[v] != newhead:
        o = loopheaders[v]
        loopheaders[v] = newhead
        #print(newhead, v, o)
        if dfs.do_isAncestor(dfs_int, newhead, v) and o in loopentries:
          for e, f in [(e, f) for e in loopentries[o] if o in loopentries and e in loopentries[o] for f in loopentries[o][e]]:
            unpropogate_irreducible(o, e, f)
        #unpropogate_irreducible(loopheaders[v], v, newhead)
        #if v in loopentries:
        #  for e in loopentries[v]:
        #    for f in loopentries[v][e]:
        #      unpropogate_irreducible(loopheaders[v], e, f)
      loopbody.add(v)
      if v in worklist: worklist.remove(v)
      for w, wpreds in loop_preds_actual(v, newhead, head, loopbody).items():
        if not dfs.do_isAncestor(dfs_int, newhead, w): continue
        elif not w in loopbody: wl.add(w)
    newhead = dfs_tree.pred[newhead] #loopheaders[newhead] if loopheaders[newhead] != 0 else dfs_tree.pred[newhead]
    if newhead is None or newhead == 0: newhead = 0; break
    wl = {v for v in (find_loop_head(z, head) if not find_loop_head(z, head) in loopbody else find_loop_head(z, newhead) for z in pred[newhead] if dfs.do_isBackEdge(dfs_tree, dfs_int, z, newhead) and z != newhead) if dfs.do_isAncestor(dfs_int, newhead, v) and not v in loopbody}
    #print(newhead, loopbody, wl, loopentries, list(find_loop_head(z, newhead) for z in pred[newhead] if dfs.do_isBackEdge(dfs_tree, dfs_int, z, newhead) and z != newhead))
  #print(loopbody)
  while len(worklist) != 0:
    v = worklist.pop()
    loopbody.add(v)
    o = loopheaders[v]
    loopheaders[v] = newhead
    #print(v, o)
    if o in loopentries:
      for e, f in [(e, f) for e in loopentries[o] if o in loopentries and e in loopentries[o] for f in loopentries[o][e]]:
        unpropogate_irreducible(o, e, f)
    for w, wpreds in loop_preds_actual(v, newhead, head, loopbody).items():
      if dfs.do_isAncestor(dfs_int, w, head): continue
      elif w != head and not w in loopbody: worklist.add(w)
