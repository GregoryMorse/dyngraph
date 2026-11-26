"""Dynamic LNF for reducible flowgraphs: single-edge incremental (Tarjan-style)
and decremental maintenance. Split from root lnf.py; audited in SPECLNF.md.
M0 note: superseded commented variants (old lnf.py:107-201) deleted; see git history.
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
import dfs
from lnf_common import NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF

def _make_overlay(pred, dfs_tree, dfs_int, loopheaders):
  #Tentative overlay shared by insertion and deletion repairs: discovered bodies and
  #lifts are recorded in newloopheads/committed and written to the real state only by
  #_commit_overlay, after EVERY closure has validated -- so a rejection (or read-only
  #probe) leaves the maintained state untouched by construction.
  newloopheads, committed = {}, []
  def eff(z): return newloopheads[z] if z in newloopheads else loopheaders[z]
  def find_loop_head(xs, head):
    while (loopheaders[xs] != 0 or xs in newloopheads) and not dfs.do_isAncestor(dfs_int, eff(xs), head):
      xs = eff(xs)
    return xs
  def collapse(head, seeds):
    #collect-validate one loop at head into the overlay; None signals irreducibility.
    #Seeds are validated too: a reducible loop body is subtree-contained, so a seed
    #outside T(head) means the candidate entry is a second entry into the component.
    for s in seeds:
      if not dfs.do_isAncestor(dfs_int, head, s): return None
    loopBody = set()
    worklist = set(seeds)
    while len(worklist) != 0:
      v = worklist.pop()
      loopBody.add(v)
      for w in pred[v]:
        if w == v or dfs.do_isBackEdge(dfs_tree, dfs_int, w, v): continue
        wprime = find_loop_head(w, head)
        if not dfs.do_isAncestor(dfs_int, head, wprime):
          return None #induced by cross, back or tree edges which extend a loop
        if wprime != head and eff(wprime) != head and not wprime in loopBody: worklist.add(wprime)
    for v in loopBody: newloopheads[v] = head
    committed.append((head, loopBody))
    return loopBody
  return newloopheads, committed, eff, find_loop_head, collapse

def _commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes):
  #single-point commit: apply lift records, discovered bodies, promotions, demotions
  newloopheads, committed = overlay[0], overlay[1]
  for head, body in committed:
    if head is None: #stale-header lift record: write overlay value, no type change
      for v in body: loopheaders[v] = newloopheads[v]
      continue
    if looptypes[head] == NONHEADER or looptypes[head] == SELF:
      if looptypes[head] == SELF: loopcounts[0] -= 1
      looptypes[head] = REDUCIBLE
      loopcounts[1] += 1
    for v in body: loopheaders[v] = head
  for h in demotes: #former headers whose every back edge the re-hang reclassified
    loopcounts[1] -= 1
    looptypes[h] = SELF if h in pred[h] else NONHEADER
    if h in pred[h]: loopcounts[0] += 1

def _rehang_repair(moved, overlay, pred, dfs_tree, dfs_int, loopheaders, looptypes):
  #Repair after a DFS re-hang of `moved` (insertion tree-adoption or deletion
  #re-attachment; the graph search may also restructure the re-hung region
  #internally). Reclassified edges may have destroyed, SHRUNK, re-rooted, or created
  #loops anywhere on the moved vertices' header chains -- those headers are the
  #AFFECTED set. (0) clear: overlay-lift every vertex whose chain passes through an
  #affected header (or broken ancestry) to its nearest unaffected valid enclosing
  #header, so no closure reads stale membership; (i-a) recompute every affected
  #header's loop and discover new headers among the moved vertices from their
  #CURRENT back edges, innermost candidates first (partial back-edge loss = body
  #shrink and full loss = dissolution fall out of the same recomputation); (i-b)
  #discover at re-attachment ancestors, where former cross/forward edges may have
  #become back edges. Returns the demotion list (affected headers whose loops
  #vanished), or None if a closure escaped its header's subtree (irreducible).
  newloopheads, committed, eff, find_loop_head, collapse = overlay
  affected = set()
  for v2 in moved:
    if looptypes[v2] == REDUCIBLE: affected.add(v2)
    h2 = loopheaders.get(v2, 0)
    if h2 != 0: affected.add(h2)
    while h2 != 0 and not dfs.do_isAncestor(dfs_int, h2, v2):
      h2 = loopheaders[h2]
      if h2 != 0: affected.add(h2)
  def lift(v2):
    h2 = loopheaders.get(v2, 0)
    h0 = h2
    while h2 != 0 and (h2 in affected or not dfs.do_isAncestor(dfs_int, h2, v2)):
      h2 = loopheaders[h2]
    if h2 != h0: newloopheads[v2] = h2; committed.append((None, {v2}))
  for v2 in moved: lift(v2)
  if len(affected) != 0: #non-moved members of affected headers need clearing too
    for v2 in loopheaders:
      if v2 == 0 or v2 in moved or v2 in newloopheads: continue
      lift(v2)
  for m in sorted(set(moved) | affected, key=lambda v2: dfs_int[v2][0], reverse=True):
    b = {find_loop_head(z, m) for z in pred[m] if z != m and dfs.do_isBackEdge(dfs_tree, dfs_int, z, m) and (eff(z) == 0 or dfs.do_isAncestor(dfs_int, m, find_loop_head(z, m)))}
    b = {z for z in b if eff(z) != m and z != m}
    if len(b) != 0 and collapse(m, b) is None: return None
  parents = {dfs_tree.pred[v] for v in moved if v in dfs_tree.pred} - set(moved) - {None}
  seen_heads = set()
  for p in parents:
    h2 = p
    while not h2 is None and h2 != 0 and not h2 in seen_heads:
      seen_heads.add(h2)
      b = {find_loop_head(z, h2) for z in pred[h2] if z != h2 and dfs.do_isBackEdge(dfs_tree, dfs_int, z, h2) and (eff(z) == 0 or dfs.do_isAncestor(dfs_int, h2, find_loop_head(z, h2)))}
      b = {z for z in b if eff(z) != h2}
      if len(b) != 0 and collapse(h2, b) is None: return None
      h2 = dfs_tree.pred[h2]
  new_heads = {hd for hd, bd in committed if hd is not None}
  return [h for h in affected if looptypes[h] == REDUCIBLE and h not in new_heads]

def do_inc_reducible_tarjan_lnf(x, y, pred, dfs_tree, dfs_int, loopcounts, loopheaders, looptypes, irreducible_is_error=True):
  #General (virtual-root) semantics. A tree-adopting insertion may reclassify former
  #cross/forward edges from the re-hung subtree into back edges that were never
  #processed as back edges. An unabsorbed back edge is NOT by itself evidence of
  #irreducibility: when the re-hung subtree's old parent was the virtual root, its old
  #entry was not a real edge and vanishes with the re-hang. Irreducibility is therefore
  #detected only by the loop closure escaping the header's subtree, and every ancestor
  #with unabsorbed admissible back-edge sources is processed, innermost first. All
  #discovered bodies are recorded in a tentative overlay (newloopheads) and committed
  #only after every closure has validated, so the routine is atomic: a rejection (or a
  #read-only probe, irreducible_is_error=False) leaves the maintained state unchanged.
  overlay = _make_overlay(pred, dfs_tree, dfs_int, loopheaders)
  newloopheads, committed, eff, find_loop_head, collapse = overlay
  demotes = []
  def reject(): #the single rejection funnel
    if not irreducible_is_error: return False
    raise ValueError("Irreducible")
  def accept(): #the single commit point (a no-op when nothing was discovered)
    if not irreducible_is_error: return True
    _commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes)
  if x == y:
    if not irreducible_is_error: return True
    if looptypes[x] == NONHEADER: looptypes[x] = SELF; loopcounts[0] += 1
    return
  if (dfs.do_isForwardEdge(dfs_tree, dfs_int, x, y) or dfs.do_isCrossEdge(dfs_int, x, y)) and loopheaders[y] != 0 and not dfs.do_isAncestor(dfs_int, loopheaders[y], x):
    return reject()
  if dfs.do_isForwardEdge(dfs_tree, dfs_int, x, y) or dfs.do_isCrossEdge(dfs_int, x, y) and loopheaders[y] == 0:
    return accept() #forward edges are trivial case
  if dfs.do_isBackEdge(dfs_tree, dfs_int, x, y):
    h = find_loop_head(x, y)
    if y == loopheaders[h]: return accept()
    if collapse(y, {h}) is None: return reject()
    return accept()
  if dfs_tree.pred[y] != x and loopheaders[y] != 0: #cross edge extending an existing loop
    h = find_loop_head(x, loopheaders[y])
    if loopheaders[y] == loopheaders[h]: return accept()
    if collapse(loopheaders[y], {h}) is None: return reject()
    return accept()
  if dfs_tree.pred[y] == x: #tree edge: full re-hang repair (see _rehang_repair);
    #the re-attachment-ancestor walk inside it covers x and all its ancestors, since
    #x is the unique re-attachment parent of an insertion's re-hung region
    demotes = _rehang_repair(dfs_tree.subTree(y), overlay, pred, dfs_tree, dfs_int, loopheaders, looptypes)
    if demotes is None: return reject()
    #(ii) enclosing-loop extension: x (and its predecessor closure) now reaches y's
    #enclosing loop's back-edge sources through the new tree edge. The header is
    #read through the overlay: y's recorded header may be a stale one the repair
    #lifted, and extending THAT loop would resurrect it.
    hy = eff(y)
    if hy != 0:
      h = find_loop_head(x, hy)
      if h != hy and eff(h) != hy:
        if collapse(hy, {h}) is None: return reject()
    return accept()
  return accept()

def do_dec_reducible_tarjan_lnf(x, y, is_forward_edge, pred, dfs_tree, dfs_int, loopcounts, loopheaders, looptypes, moved=None):
  #moved (optional): for a tree-edge deletion, the PRE-deletion dfs_tree.subTree(y) --
  #the set of vertices the DFS repair may have re-hung. Two repairs depend on it:
  #re-hung vertices whose headers are no longer DFS ancestors are lifted to their
  #nearest still-valid enclosing loop, and re-attachment may reclassify former
  #cross/forward edges into back edges, requiring new-loop discovery (closure
  #validated; an escaping closure means the deletion made the jungle-relative graph
  #irreducible and raises, mirroring the insertion-side rejection).
  curloops = {}
  def find_loop_head(xs, head):
    if xs in curloops: return curloops[xs]
    checked = {xs}
    while loopheaders[xs] != 0 and not dfs.do_isAncestor(dfs_int, loopheaders[xs], head):
      xs = loopheaders[xs]
      checked.add(xs)
    for x in checked: curloops[x] = xs
    return xs
  if moved is not None:
    #the DFS repair re-hung the pre-deletion T(y) (graph-search re-attachment can
    #also restructure it internally, reversing former back edges exactly as an
    #insertion re-hang does), so run the full symmetric repair BEFORE the dispatch
    #below reads any loop state. An escaping closure means the deletion made the
    #jungle-relative graph irreducible: raise BEFORE any mutation (atomic reject),
    #mirroring the insertion-side rejection.
    overlay = _make_overlay(pred, dfs_tree, dfs_int, loopheaders)
    demotes = _rehang_repair(moved, overlay, pred, dfs_tree, dfs_int, loopheaders, looptypes)
    if demotes is None: raise ValueError("Irreducible")
    _commit_overlay(overlay, demotes, pred, loopcounts, loopheaders, looptypes)
  if x == y:
    if looptypes[x] == SELF: looptypes[x] = NONHEADER; loopcounts[0] -= 1
    return
  if is_forward_edge or dfs.do_isBackCrossEdge(dfs_int, x, y) and loopheaders[y] == 0: return
  #x affects loop structure only if it belongs to a loop OR heads one (the latter was
  #formerly excluded by an early return that relied on the reachable model; under
  #general virtual-root semantics x can head a loop whose body-sustaining edge is
  #being removed, e.g. deleting (4,6) from 1[isolated], 10->4, 6->4, 4->6)
  if loopheaders[x] == 0 and (looptypes[x] == NONHEADER or looptypes[x] == SELF): return
  if moved is None and dfs.do_isBackCrossEdge(dfs_int, x, y):
    head = loopheaders[y]
    while head != 0 and not dfs.do_isAncestor(dfs_int, head, x):
      head = loopheaders[head]
    if head == 0: return
    worklist = {find_loop_head(x, head)} # | {find_loop_head(z, head) for z in pred[x] if dfs.do_isBackEdge(dfs_tree, dfs_int, z, x) and z != x}
  elif y == loopheaders[x]: #back edge removed
    head, worklist = y, {x}
    #assert dfs.do_isBackEdge(dfs_tree, dfs_int, x, y)
  elif x == loopheaders[y]: #tree edge removed
    head, worklist = x, {y}
    #assert not dfs.do_isBackEdge(dfs_tree, dfs_int, x, y)
    #head = dfs_tree.lca(x, y)
    #worklist = {find_loop_head(x, head)}
  else: #tree or back edge removed
    parentx, s = set(), x #compute nearest common loop header (set: O(1) membership)
    while s != 0: parentx.add(s); s = loopheaders[s]
    head = y
    while head != 0 and not head in parentx: head = loopheaders[head]
    if head == 0: return
    worklist = {find_loop_head(x, head)}
  term = loopheaders[dfs_tree.lca(x, y)]
  wl = {v for v in (find_loop_head(z, head) for z in pred[head] if z != head and dfs.do_isBackEdge(dfs_tree, dfs_int, z, head) and z != head) if loopheaders[v] == head}
  if len(wl) == 0 and (looptypes[head] == REDUCIBLE or looptypes[head] == IRREDUCIBLE):
    loopcounts[1] -= 1
    looptypes[head] = SELF if head in pred[head] else NONHEADER
    if head in pred[head]: loopcounts[0] += 1
  newhead = head
  loopbody = set()
  #print(head, worklist, wl)
  while True: #must recompute reachability
    if all(any(dfs.do_isAncestor(dfs_int, z, w) for w in wl) for z in worklist): break #reachability shortcut for some cases where cross edges are not involved
    #either worklist is a cross edge or no longer reaches a loop back edge removing it from the loop
    #one idea is to try to use the DFS tree and minimize graph checks
    #a cross edge still reaches a loop back edge if: any of its DFS tree children reaches a loop back edge or one of its successor cross edges does
    while len(wl) != 0:
      v = wl.pop()
      loopheaders[v] = newhead
      loopbody.add(v)
      if v in worklist: worklist.remove(v)
      for w in pred[v]:
        if w == v or dfs.do_isBackEdge(dfs_tree, dfs_int, w, v): continue
        wprime = find_loop_head(w, head)
        if (loopheaders[wprime] == head or loopheaders[wprime] == newhead) and not wprime in loopbody: wl.add(wprime)
    newhead = loopheaders[newhead]
    if newhead == 0 or len(worklist) == 0: break
    wl = {v for v in (find_loop_head(z, head) for z in pred[newhead] if z != newhead and dfs.do_isBackEdge(dfs_tree, dfs_int, z, newhead)) if (loopheaders[v] == head or loopheaders[v] == newhead) and not v in loopbody}
  while len(worklist) != 0:
    v = worklist.pop()
    loopheaders[v] = newhead
    for w in pred[v]:
      if w == v or dfs.do_isBackEdge(dfs_tree, dfs_int, w, v): continue
      wprime = find_loop_head(w, head)
      if loopheaders[wprime] == head and not wprime in loopbody: worklist.add(wprime)
