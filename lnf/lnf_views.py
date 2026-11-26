"""SPECLNF.md M6: the other three LNF definitions as views over the maintained
dynamic Havlak core (loopcounts, loopheaders, looptypes, loopentries).

- reduced_havlak_view: Ramalingam's reduced Havlak forest derived from the core in a
  single union-find pass over the maintained state -- no graph traversal and no offline
  loop recomputation (the pass mirrors havlak_to_reduced_havlak, which by invariants
  I1-I4 consumes exactly the state the core maintains).
- steensgaard_view: nested-SCC forest derived from the core; the top level of every
  region comes from core state alone (transitive bodies = SCCs, loopentries = entry
  edges), purely reducible regions are copied verbatim, and recursive SCC graph work
  runs only inside outermost regions containing an IRREDUCIBLE header.
- sgl_view: Sreedhar-Gao-Lee derived from the Steensgaard view through the offline
  steensgaard_to_sgl converter (plus the core copy on reducible graphs).

verify_dyn_lnf_views cross-verifies all three views per operation against the offline
oracles on interleaved reachable-model sequences, and additionally probes the
DFS-independence of the reduced forest by comparing against an oracle computed on a
differently-ordered DFS.
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
import graph
import dfs
import dominators
from lnf_common import NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF
from lnf_offline import reduced_havlak_loops, sreedhar_gao_lee_loops, modified_sreedhar_gao_lee_loops, steensgaard_loops, steensgaard_to_sgl, refined_havlak_loops, havlak_fix_loops
import lnf_verify

def reduced_havlak_view(succ, dfs_int, dfs_revint, dom_tree, loopcounts, loopheaders, looptypes, loopentries):
  #one pass over the maintained core state in preorder, merging IRREDUCIBLE
  #parent-child header pairs that share an entry node and satisfy the Undom property
  #(mirrors havlak_to_reduced_havlak); O(n alpha(n)) after the O(n log n) order sort
  loopParent, type = dict(loopheaders), dict(looptypes)
  loopHeads = {}
  if loopcounts[2] == 0: return loopParent, type, loopHeads
  rlh = graph.DisjointSet(succ)
  for x in sorted(succ, key=lambda v: dfs_int[v][0]):
    if type[x] == IRREDUCIBLE:
      if loopParent[x] != 0 and type[loopParent[x]] == IRREDUCIBLE and not dom_tree.isAncestor(x, loopParent[x]) and x in loopentries and loopParent[x] in loopentries and len(set(loopentries[x]).intersection(loopentries[loopParent[x]])) != 0:
        lp = rlh.find(loopParent[x])
        if not lp in loopHeads: loopHeads[lp] = set()
        loopHeads[lp] |= {x} | (set() if not x in loopHeads else loopHeads[x])
        rlh.union(lp, x, True)
        if x in loopHeads: del loopHeads[x]
    if loopParent[x] != 0:
      lp = rlh.find(loopParent[x])
      if lp != loopParent[x]: loopParent[x] = lp
  return loopParent, type, loopHeads

def steensgaard_view(root, succ, pred, dfs_int, loopcounts, loopheaders, looptypes, loopentries):
  #Steensgaard's nested-SCC forest derived from the maintained Havlak core.
  #Core facts used (each a consequence of I1-I4 + Lemma T, validated by the suite):
  #  - every nontrivial top-level SCC equals the TRANSITIVE body of a unique outermost
  #    Havlak header m (m = the SCC's minimum-preorder node = Steensgaard's header);
  #  - its entry nodes are exactly {m} plus the keys of loopentries[m], with external
  #    predecessor sets given by loopentries[m] itself;
  #  - inside a purely reducible region the two forests coincide, so the core is
  #    copied verbatim and NO graph traversal happens there.
  #Graph work (recursive SCC, faithful to steensgaard_loops) is therefore confined to
  #outermost regions that contain an IRREDUCIBLE header.
  loopParent = {x: loopheaders[x] for x in pred}
  loopType = {x: looptypes[x] for x in pred}
  loopEntries = {}
  if loopcounts[2] == 0: return loopParent, loopType, loopEntries
  import sccreach
  def scc_loops(subg, parent): #faithful replica of steensgaard_loops' recursion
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
        if len(entries) == 0:
          for x in scc:
            if x != parent:
              loopParent[x] = parent
              loopType[x] = SELF if x in subg[x] else NONHEADER
          continue
        if len(entries) != 1:
          header = min(entries, key=lambda z: dfs_int[z][0])
          loopParent[header] = parent
          loopType[header] = IRREDUCIBLE
          for x in entries:
            if x == header: continue
            loopParent[x] = 0
            loopType[x] = IRREDUCIBLE
          loopEntries[header] = entries
        else:
          header = next(iter(entries))
          loopParent[header] = parent
          loopType[header] = REDUCIBLE
        nextgraph = {}
        for x in scc:
          nextgraph[x] = {z for z in subg[x] if z in scc} if not x in entries else set()
        scc_loops(nextgraph, header)
  children = {}
  for x in pred:
    if loopheaders[x] != 0: children.setdefault(loopheaders[x], []).append(x)
  for m in pred:
    if loopheaders[m] != 0 or (looptypes[m] != REDUCIBLE and looptypes[m] != IRREDUCIBLE): continue
    S, stack, has_irr = set(), [m], False
    while len(stack) != 0:
      v = stack.pop()
      if v in S: continue
      S.add(v)
      if looptypes[v] == IRREDUCIBLE: has_irr = True
      stack.extend(children.get(v, ()))
    if not has_irr: continue #purely reducible region: the copied core is already Steensgaard
    entries = {m: {p for p in pred[m] if not p in S}}
    if m in loopentries:
      for v in loopentries[m]:
        if v != m: entries[v] = set(loopentries[m][v])
    if len(entries) != 1:
      loopType[m] = IRREDUCIBLE
      loopEntries[m] = entries
    else:
      loopType[m] = REDUCIBLE
    loopParent[m] = 0
    nextgraph = {x: ({z for z in pred[x] if z in S} if not x in entries else set()) for x in S}
    scc_loops(nextgraph, m)
  return loopParent, loopType, loopEntries

def sgl_view(root, succ, pred, dfs_tree, dfs_int, dom_tree, loopcounts, loopheaders, looptypes, loopentries):
  if loopcounts[2] == 0:
    #reducible graph: Sreedhar-Gao-Lee coincides with the Havlak core
    return {x: loopheaders[x] for x in pred}, {x: looptypes[x] for x in pred}, {}
  #derive via the Steensgaard view and the offline Steensgaard->SGL converter (which
  #does its region reach-under work plus one dom-level sweep; region-scoping the sweep
  #is the remaining upgrade)
  st = steensgaard_view(root, succ, pred, dfs_int, loopcounts, loopheaders, looptypes, loopentries)
  return steensgaard_to_sgl(succ, pred, dfs_tree, dfs_int, dom_tree, st)

def refined_havlak_view(root, succ, pred, dfs_tree, dfs_int, dfs_revint, loopcounts, loopheaders, looptypes):
  #Havlak's refined forest (original paper) as a view over the core: on reducible
  #states the refinement only inserts preheaders -- the forest over original nodes IS
  #the core, and each preheader lands in its target's enclosing loop as a NONHEADER;
  #on irreducible states fall back to the offline transformation+rerun (region-scoping
  #is future work, alongside the SGL converter sweep)
  if loopcounts[2] == 0:
    added_nodes, added_edges, deleted_edges = havlak_fix_loops(pred, dfs_tree, dfs_int, dfs_revint)
    header = {x: loopheaders[x] for x in pred}; header[0] = 0
    type = {x: looptypes[x] for x in pred}; type[0] = NONHEADER
    split = {x: y for x, y in added_edges if x in added_nodes}
    for x, w in split.items():
      header[x] = loopheaders[w]
      type[x] = NONHEADER
    return header, type, split
  return refined_havlak_loops(root, succ, pred, dfs_tree, dfs_int, dfs_revint)

def canonical_loops(succ, loopParent, looptypes, loopHeads):
  #DFS-independent canonical form of a loop forest: the family of loops as
  #(TRANSITIVE member set, type) pairs, with self-loops normalized. Transitive
  #closure matters: in the parent-pointer encoding an inner cluster participates in
  #its enclosing loop only through its header, and which cluster member is the header
  #is DFS-dependent; the full member sets quotient that choice away. Self-loop
  #normalization matters: a node's single type slot subsumes its SELF mark when the
  #node is also elected an (IRR)REDUCIBLE header, and that election is DFS-dependent,
  #so self-loops are re-derived from the graph instead. The family is laminar (loops
  #nest or are disjoint), so set containment uniquely reconstructs the nesting forest
  #and no parent pointers need comparing.
  children = {}
  for x, h in loopParent.items():
    if h != 0: children.setdefault(h, []).append(x)
  def members(h):
    out, stack = set(), [h]
    while len(stack) != 0:
      v = stack.pop()
      if v in out: continue
      out.add(v)
      stack.extend(children.get(v, ()))
      if v in loopHeads: stack.extend(loopHeads[v])
    return out
  loops = {(frozenset(members(h)), t) for h, t in looptypes.items() if t == REDUCIBLE or t == IRREDUCIBLE}
  loops |= {(frozenset({x}), SELF) for x in succ if x in succ[x]}
  return loops

def check_views(root, succ, pred, d, l, probe_dfs_independence=True):
  #cross-verify all three views against their offline oracles for the current state
  fresh_tree, fresh_int, fresh_revint = dfs.do_dfs([root], succ, d[1])
  dom_tree = dominators.tarjan_doms(root, succ)
  rhv = reduced_havlak_view(succ, d[1], d[2], dom_tree, l[0], l[1], l[2], l[3])
  rho = reduced_havlak_loops(pred, fresh_tree, fresh_int, fresh_revint)
  if rhv != rho:
    raise ValueError("reduced-Havlak view diverged from oracle", {x: sorted(y) for x, y in succ.items()}, rhv, rho)
  dfs_dependent = 0
  if probe_dfs_independence:
    #measurement, not an assertion: even the canonical (transitive, self-loop
    #normalized) loop family of the common-entry reduced forest can differ between
    #DFS orders — Ramalingam's rlh merge joins only irreducible loops sharing an
    #entry vertex, so nested irreducible sub-loops without a common entry stay
    #DFS-dependent (anticipated by the reduced_havlak_loops comment: the minimal
    #forest would also join irreducible loops that do not dominate each other)
    alt_tree, alt_int, alt_revint = dfs.do_dfs([root], succ)  #natural (insertion) order DFS
    rha = reduced_havlak_loops(pred, alt_tree, alt_int, alt_revint)
    if canonical_loops(succ, *rha) != canonical_loops(succ, *rho): dfs_dependent = 1
  stv = steensgaard_view(root, succ, pred, d[1], l[0], l[1], l[2], l[3])
  sto = steensgaard_loops(root, pred, fresh_int)
  if stv != sto:
    raise ValueError("Steensgaard view diverged from oracle", {x: sorted(y) for x, y in succ.items()}, stv, sto)
  sglv = sgl_view(root, succ, pred, d[0], d[1], dom_tree, l[0], l[1], l[2], l[3])
  sglo = sreedhar_gao_lee_loops(pred, fresh_tree, fresh_int, dom_tree)
  if sglv != sglo:
    raise ValueError("SGL view diverged from oracle", {x: sorted(y) for x, y in succ.items()}, sglv, sglo)
  msgl = modified_sreedhar_gao_lee_loops(pred, fresh_tree, fresh_int, dom_tree)
  if sglo != msgl:
    raise ValueError("SGL oracle pair disagrees", {x: sorted(y) for x, y in succ.items()}, sglo, msgl)
  rfv = refined_havlak_view(root, succ, pred, d[0], d[1], d[2], l[0], l[1], l[2])
  rfo = refined_havlak_loops(root, succ, pred, fresh_tree, fresh_int, fresh_revint)
  if rfv != rfo:
    raise ValueError("refined-Havlak view diverged from oracle", {x: sorted(y) for x, y in succ.items()}, rfv, rfo)
  return dfs_dependent

def verify_dyn_lnf_views(output_dir, seeds=30, steps=200, maxnodes=9, seed0=0):
  #interleaved reachable-model sequences; per op maintain the Havlak core, then derive
  #and cross-verify all three views (SPECLNF.md M6); also tallies how often the
  #common-entry reduced forest's canonical loop family is DFS-dependent
  import random
  root = 1
  probes, dependent, irrstates = 0, 0, 0
  for s in range(seed0, seed0 + seeds):
    rng = random.Random(s)
    succ, pred, d, l = lnf_verify._lnf_seq_state(root)
    next_node = 2
    for step in range(steps):
      edges = [(a, b) for a in succ for b in succ[a]]
      if len(edges) == 0 or rng.random() < 0.6:
        seen, ab = lnf_verify.reachable_from(succ, root), None
        for _ in range(30):
          a = rng.choice(sorted(seen))
          if next_node <= maxnodes and rng.random() < 0.3: b = next_node
          else: b = rng.choice(sorted(succ))
          if not b in succ or not b in succ[a]: ab = (a, b); break
        if ab is None: continue
        a, b = ab
        if b == next_node: next_node += 1
        lnf_verify._lnf_seq_add(succ, pred, d, l, a, b)
        lnf_verify._lnf_seq_check(("add", a, b, s, step), root, succ, pred, d, l)
      else:
        rng.shuffle(edges)
        picked = None
        for a, b in edges:
          succ[a].remove(b); pred[b].remove(a)
          seen = lnf_verify.reachable_from(succ, root)
          if all(x in seen or len(succ[x]) == 0 and len(pred[x]) == 0 for x in succ):
            picked = (a, b); break
          succ[a].add(b); pred[b].add(a)
        if picked is None: continue
        a, b = picked
        succ[a].add(b); pred[b].add(a) #undo probe; _lnf_seq_rem re-removes with DFS/LNF updates
        lnf_verify._lnf_seq_rem(root, succ, pred, d, l, a, b)
        lnf_verify._lnf_seq_check(("rem", a, b, s, step), root, succ, pred, d, l)
      dependent += check_views(root, succ, pred, d, l)
      probes += 1
      if l[0][2] > 0: irrstates += 1
  print("lnf views verified over %d states (%d containing an irreducible header); reduced-Havlak canonical family DFS-dependent in %d (%.2f%% of all states, %.2f%% of irreducible-bearing states)" % (probes, irrstates, dependent, 100.0 * dependent / max(probes, 1), 100.0 * dependent / max(irrstates, 1)))

if __name__ == "__main__":
  verify_dyn_lnf_views(None, seeds=5, steps=100)
  print("lnf views verification passed")
